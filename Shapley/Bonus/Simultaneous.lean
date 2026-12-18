module
public import Shapley.Bonus.Paths
public import Shapley.Bonus.Variation

@[expose] public section
open MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section
namespace Bonus.Stability

/-!
# Simultaneous implementation of a finite list

A single coupled experiment produces all the requested payouts. With
high probability one selector explains the whole sample. Including the
quota observations forces that same explanation to be an order.
-/

variable {P : Type} [Fintype P] [DecidableEq P] {F : Rule P} {ε γ δ : ℝ≥0∞}

lemma decode {z v : Plan P} (c : Code z v) (σ : Selector P) {y : Pay P}
    (p : Path (v-z) univ (award z σ) y) (u : y ∈ Set.range (award v)) :
    y = award v σ := by
  obtain ⟨τ,e⟩ := path_iff.mp p
  change y = award z σ + award (v-z) τ at e
  obtain ⟨ρ,rfl⟩ := u
  have a := c σ τ ρ e.symm
  rw [←a,award_sub] at e
  simpa only [add_sub_cancel] using e

lemma union_cost {Ω J : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {b : ℝ≥0∞} (s : Finset J) (e : J → Set Ω) (h : ∀ j ∈ s, μ (e j) ≤ b) :
    μ (⋃ j ∈ s, e j) ≤ s.card*b := by
  apply (measure_biUnion_finset_le s e).trans
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

theorem common_selector (h : LocalError F ε) (hz : StartsZero F) (s : Finset (Plan P)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (Y : Plan P → Ω → Pay P),
      IsProbabilityMeasure ρ ∧ (∀ v ∈ s, Measurable (Y v) ∧ ρ.map (Y v) = F.law v) ∧
      ρ {a | ¬∃ σ : Selector P, ∀ v ∈ s, Y v a = award v σ} ≤
        (2*(s.card:ℝ≥0∞)+1)*cost P ε := by
  obtain ⟨z,_,codes⟩ := Binary.simultaneous s
  obtain ⟨Ω,inst,ρ,X,Y,pr,mx,l,targets⟩ := common h z s
  refine ⟨Ω,inst,ρ,Y,pr,fun v hv => ⟨(targets v hv).1,(targets v hv).2.1⟩,?_⟩
  let fail := fun v => {a | ¬ Path (v-z) univ (X a) (Y v a)}
  let outside := fun v => Y v ⁻¹' (Set.range (award v))ᶜ
  have err : ρ (X ⁻¹' (Set.range (award z))ᶜ) ≤ cost P ε := by
    rw [←Measure.map_apply mx (Set.finite_range (award z)).measurableSet.compl,l]
    exact support h hz _
  have bad (v) (hv : v ∈ s) : ρ (fail v ∪ outside v) ≤ cost P ε + cost P ε := by
    obtain ⟨my,r,e⟩ := targets v hv
    refine (measure_union_le _ _).trans (add_le_add e ?_)
    unfold outside
    rw [←Measure.map_apply my (Set.finite_range (award v)).measurableSet.compl,r]
    exact support h hz _
  have sub : {a | ¬∃ σ : Selector P, ∀ v ∈ s, Y v a = award v σ} ⊆
      (X ⁻¹' (Set.range (award z))ᶜ) ∪ ⋃ v ∈ s, (fail v ∪ outside v) := by
    intro a no
    by_cases start : X a ∈ Set.range (award z)
    · obtain ⟨σ,eq⟩ := start
      right
      by_contra miss
      apply no
      refine ⟨σ,?_⟩
      intro v hv
      have e : a ∉ fail v ∪ outside v := fun hv' => miss (Set.mem_iUnion₂.mpr ⟨v,hv,hv'⟩)
      have p : Path (v-z) univ (X a) (Y v a) := by
        by_contra c
        exact e (Or.inl c)
      apply decode (codes v hv) σ (by rw [eq]; exact p)
      by_contra c
      exact e (Or.inr c)
    exact Or.inl start
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  apply (add_le_add err (union_cost s _ bad)).trans
  apply le_of_eq
  ring

lemma negative_measurable (P : Type) [Fintype P] :
    MeasurableSet {x : Pay P | ¬ ∀ i, 0 ≤ x i} := by
  have e : {x : Pay P | ∀ i, 0 ≤ x i} = ⋂ i : P, {x | 0 ≤ x i} := by
    ext
    simp
  refine MeasurableSet.compl (s:={x : Pay P | ∀ i, 0 ≤ x i}) ?_
  rw [e]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)

theorem common_order (h : LocalError F ε) (hz : StartsZero F) (hq : VotingError F γ)
    (s : Finset (Plan P)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (Y : Plan P → Ω → Pay P),
      IsProbabilityMeasure ρ ∧ (∀ v ∈ s, Measurable (Y v) ∧ ρ.map (Y v) = F.law v) ∧
      ρ {a | ¬∃ π : Order P, ∀ v ∈ s, Y v a = marginal v π} ≤
        (2*((s.card:ℝ≥0∞)+Fintype.card P)+1)*cost P ε + Fintype.card P*γ := by
  let t := s ∪ univ.image (quota (P:=P))
  have sub : s ⊆ t := subset_union_left
  have votes (k : Rank P) : quota k ∈ t := mem_union_right _ (mem_image_of_mem quota (mem_univ k))
  obtain ⟨Ω,inst,ρ,Y,pr,targets,err⟩ := common_selector h hz t
  refine ⟨Ω,inst,ρ,Y,pr,fun v hv => targets v (sub hv),?_⟩
  let fail := fun k : Rank P => {a | ¬ ∀ i, 0 ≤ Y (quota k) a i}
  have bad (k : Rank P) (_ : k ∈ univ) : ρ (fail k) ≤ γ := by
    obtain ⟨m,l⟩ := targets _ (votes k)
    change ρ (Y (quota k) ⁻¹' {x | ¬ ∀ i, 0 ≤ x i}) ≤ γ
    rw [←Measure.map_apply m (negative_measurable P),l]
    exact hq k
  have contain : {a | ¬∃ π : Order P, ∀ v ∈ s, Y v a = marginal v π} ⊆
      {a | ¬∃ σ : Selector P, ∀ v ∈ t, Y v a = award v σ} ∪ ⋃ k ∈ univ, fail k := by
    intro a no
    apply or_iff_not_imp_right.mpr
    rintro ok ⟨σ,e⟩
    have good : Good σ := by
      intro k
      rw [←e _ (votes k)]
      by_contra c
      exact ok (Set.mem_iUnion₂.mpr ⟨k,mem_univ k,c⟩)
    obtain ⟨π,rfl⟩ := order_of_good good
    exact no ⟨π,fun v hv => (e _ (sub hv)).trans (marginal_eq v π).symm⟩
  have count : t.card ≤ s.card + Fintype.card P := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_left
    simpa [Rank] using (card_image_le (s:=(univ : Finset (Rank P))) (f:=quota))
  apply (measure_mono contain).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add err (union_cost univ fail bad)).trans
  simp only [card_univ,Rank,Fintype.card_fin]
  have a : (t.card:ℝ≥0∞) ≤ s.card+(Fintype.card P:ℝ≥0∞) := by exact_mod_cast count
  exact add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left a zero_le) le_rfl) zero_le) le_rfl

#print axioms common_selector
#print axioms common_order
end Bonus.Stability
