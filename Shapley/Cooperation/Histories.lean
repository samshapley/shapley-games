module
public import Shapley.Cooperation.Repeated
public import Mathlib.Data.List.OfFn

@[expose] public section
open MeasureTheory ProbabilityTheory
noncomputable section
namespace BorelCompetition

/-!
# Public histories as products of actions

The chart formulation used in the equilibrium argument agrees with the
usual formulation by one measurable probability kernel per date. In
particular there is no additional regularity assumption on a strategy.
Histories have the most recent observation first.
-/

variable {s : Menu} {A : Type} [MeasurableSpace A]
abbrev Record (s : Menu) (n : ℕ) := Fin n → Bool × Col s

lemma record_chart (s : Menu) (n : ℕ) :
    Chart (fun z : Record s n => List.ofFn z) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero]
    exact .const _
  | succ n ih =>
    let tail : Record s (n+1) → Record s n := fun z i => z i.succ
    have mt : Measurable tail := measurable_pi_iff.mpr fun i => measurable_pi_apply i.succ
    have mh : Measurable (fun z : Record s (n+1) => z 0) := measurable_pi_apply _
    simp only [List.ofFn_succ]
    exact .cons (ih.pull mt) mh.fst mh.snd

lemma factor_chart {Ω : Type} [MeasurableSpace Ω] {h : Ω → Hist s} (hh : Chart h) :
    ∃ (n : ℕ) (f : Ω → Record s n), Measurable f ∧ ∀ z, List.ofFn (f z) = h z := by
  induction hh with
  | const l => exact ⟨l.length,fun _ => l.get,measurable_const,fun _ => List.ofFn_get l⟩
  | @cons h x y _ hx hy ih =>
    obtain ⟨n,f,mf,e⟩ := ih
    refine ⟨n+1,fun z => Fin.cons (x z,y z) (f z),?_,?_⟩
    · apply measurable_pi_iff.mpr
      intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hx.prodMk hy
      | succ i => simpa only [Fin.cons_succ] using measurable_pi_iff.mp mf i
    · intro z
      rw [List.ofFn_cons,e]

theorem adapted_iff (v : Hist s → A) :
    Adapted v ↔ ∀ n, Measurable (fun z : Record s n => v (List.ofFn z)) := by
  constructor
  · exact fun hv n => hv (record_chart s n)
  · intro hv Ω m h hh
    obtain ⟨n,f,mf,e⟩ := factor_chart hh
    simpa only [Function.comp_def,e] using (hv n).comp mf

/-- Restrict a behavioral strategy to one date. -/
def atDate (X : Strategy s A) (n : ℕ) : Kernel (Record s n) A :=
  ⟨fun z => X.law (List.ofFn z),(adapted_iff _).mp X.adapted n⟩

instance (X : Strategy s A) (n : ℕ) : IsMarkovKernel (atDate X n) :=
  ⟨fun z => X.prob (List.ofFn z)⟩

/-- Every family of ordinary Markov kernels, including diffuse laws,
is represented by exactly one strategy. -/
theorem all_kernels (K : ∀ n, Kernel (Record s n) A) (hk : ∀ n, IsMarkovKernel (K n)) :
    ∃! X : Strategy s A, ∀ n z, X.law (List.ofFn z) = K n z := by
  let law : Hist s → Measure A := List.ofFnRec (C:=fun _ => Measure A) (fun n z => K n z)
  have e (n) (z : Record s n) : law (List.ofFn z) = K n z := by
    simp only [law,List.ofFnRec_ofFn]
  have prob : ∀ h, IsProbabilityMeasure (law h) := by
    rw [List.forall_iff_forall_tuple]
    intro n z
    rw [e]
    exact (hk n).isProbabilityMeasure z
  have valid : Adapted law := by
    rw [adapted_iff]
    intro n
    simp only [e]
    exact (K n).measurable
  refine ⟨⟨law,prob,valid⟩,e,?_⟩
  rintro ⟨w,p,v⟩ hw
  have same : w = law := by
    funext h
    rw [←List.ofFn_get h]
    exact (hw _ _).trans (e _ _).symm
  cases same
  rfl

#print axioms adapted_iff
#print axioms all_kernels
end BorelCompetition
