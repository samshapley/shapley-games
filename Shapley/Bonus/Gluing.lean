module
public import Shapley.Bonus.Stability
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped Classical MeasureTheory ProbabilityTheory ENNReal
noncomputable section
namespace Bonus.Stability

/-!
# Sampling a new comparison conditionally on the preceding payout

The comparison can have an unrelated underlying probability space.
Only the payout space needs to be standard Borel. The extension keeps
the entire old experiment, including any other targets already sampled.
-/

section Extension
variable {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]

lemma transport_joint (ρ : Measure Ω) [IsProbabilityMeasure ρ] (f : Ω → A)
    (hf : Measurable f) (K : Kernel A B) [IsMarkovKernel K] :
    (ρ ⊗ₘ K.comap f hf).map (fun z => (f z.1,z.2)) = (ρ.map f) ⊗ₘ K := by
  ext E he
  have m : Measurable (fun z : Ω × B => (f z.1,z.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply m he,Measure.compProd_apply (m he),Measure.compProd_apply he,
    lintegral_map (Kernel.measurable_kernel_prodMk_left he) hf]
  rfl

theorem extend_joint [StandardBorelSpace B] [Nonempty B]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (f : Ω → A) (hf : Measurable f)
    {Ξ : Type} [MeasurableSpace Ξ] (η : Measure Ξ) [IsProbabilityMeasure η]
    (x : Ξ → A) (y : Ξ → B) (hx : Measurable x) (hy : Measurable y)
    (eq : ρ.map f = η.map x) :
    ∃ τ : Measure (Ω × B), IsProbabilityMeasure τ ∧ τ.map Prod.fst = ρ ∧
      τ.map Prod.snd = η.map y ∧
      τ.map (fun z => (f z.1,z.2)) = η.map (fun w => (x w,y w)) := by
  let K := condDistrib y x η
  let τ := ρ ⊗ₘ K.comap f hf
  have joint : τ.map (fun z => (f z.1,z.2)) = η.map (fun w => (x w,y w)) := by
    rw [transport_joint ρ f hf,eq]
    exact compProd_map_condDistrib hx.aemeasurable hy.aemeasurable
  refine ⟨τ,inferInstance,Measure.fst_compProd _ _,?_,joint⟩
  have h := congrArg (Measure.map (@Prod.snd A B)) joint
  have m : Measurable (fun z : Ω × B => (f z.1,z.2)) := (hf.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_map measurable_snd m,
    Measure.map_map measurable_snd (hx.prodMk hy)] at h
  exact h

end Extension

variable {P : Type} [Fintype P] {μ ν ξ : Measure (Pay P)}
  {R S T : Pay P → Pay P → Prop} {ε δ : ℝ≥0∞}

def Observable (R : Pay P → Pay P → Prop) : Prop :=
  MeasurableSet {z : Pay P × Pay P | R z.1 z.2}

theorem ApproxMatch.extend [IsProbabilityMeasure μ] (a : ApproxMatch μ ν R ε)
    (r : Observable R) {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] (f : Ω → Pay P) (hf : Measurable f) (law : ρ.map f = μ) :
    ∃ τ : Measure (Ω × Pay P), IsProbabilityMeasure τ ∧ τ.map Prod.fst = ρ ∧
      τ.map Prod.snd = ν ∧ τ {z | ¬R (f z.1) z.2} ≤ ε := by
  obtain ⟨Ξ,inst,η,x,y,hx,hy,ex,ey,fail⟩ := a
  have : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mp
    (by rw [ex]; infer_instance)
  obtain ⟨τ,prob,l,u,j⟩ := extend_joint ρ f hf η x y hx hy (law.trans ex.symm)
  refine ⟨τ,prob,l,u.trans ey,?_⟩
  let bad := {z : Pay P × Pay P | R z.1 z.2}ᶜ
  have b : MeasurableSet bad := MeasurableSet.compl r
  have e := congrArg (fun t : Measure (Pay P × Pay P) => t bad) j
  have m : Measurable (fun z : Ω × Pay P => (f z.1,z.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  simp only [Measure.map_apply m b,
    Measure.map_apply (hx.prodMk hy) b] at e
  exact le_trans e.le fail

theorem ApproxMatch.glue [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : ApproxMatch μ ν R ε) (b : ApproxMatch ν ξ S δ)
    (r : Observable R) (s : Observable S) (combine : ∀ x y z, R x y → S y z → T x z) :
    ApproxMatch μ ξ T (ε+δ) := by
  obtain ⟨Ω,inst,η,x,y,hx,hy,ex,ey,fail⟩ := a
  have : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mp
    (by rw [ex]; infer_instance)
  obtain ⟨τ,_,l,u,q⟩ := b.extend s η y hy ey
  refine ⟨Ω × Pay P,inferInstance,τ,x ∘ Prod.fst,Prod.snd,hx.comp measurable_fst,
    measurable_snd,?_,u,?_⟩
  · rw [←Measure.map_map hx measurable_fst,l,ex]
  have bad : MeasurableSet {w | ¬R (x w) (y w)} :=
    ((show MeasurableSet {z : Pay P × Pay P | R z.1 z.2} from r).preimage (hx.prodMk hy)).compl
  have p : τ (Prod.fst ⁻¹' {w | ¬R (x w) (y w)}) ≤ ε := by
    rw [←Measure.map_apply measurable_fst bad,l]
    exact fail
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add p q))
  intro z h
  by_cases c : R (x z.1) (y z.1)
  · exact Or.inr (fun e => h (combine _ _ _ c e))
  exact Or.inl c

#print axioms extend_joint
#print axioms ApproxMatch.glue
end Bonus.Stability
