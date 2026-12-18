module
public import Shapley.Bonus.Simultaneous

@[expose] public section
open MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section
namespace Bonus.Stability

/-!
# A simultaneous total variation bound

The comparison here is on an entire finite family of games. Its reference
law draws one uniform order for all of them. The coupled law we construct
has precisely the prescribed marginal at each game. Nothing is required
of an arbitrary pre-existing joint law across different games.
-/

variable {P : Type} [Fintype P] [DecidableEq P] {F : Rule P} {ε γ δ : ℝ≥0∞}

abbrev Reports (s : Finset (Plan P)) := ↥s → Pay P

def report (s : Finset (Plan P)) (π : Order P) : Reports s := fun v => marginal v.val π

def reference (s : Finset (Plan P)) : Measure (Reports s) :=
  ∑ π : Order P, uniform P • Measure.dirac (report s π)

lemma reference_apply (s : Finset (Plan P)) (E : Set (Reports s)) :
    reference s E = ∑ π : Order P, if report s π ∈ E then uniform P else 0 := by
  simp only [reference,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply]
  apply sum_congr rfl
  intro π _
  by_cases h : report s π ∈ E <;> simp [h]

instance prob_reference (s : Finset (Plan P)) : IsProbabilityMeasure (reference s) :=
  ⟨by simpa [reference_apply] using uniform_total P⟩

lemma rank_transfer (hs : SymmetryError F δ) (s : Finset (Plan P)) (E : Set (Reports s)) :
    F.law pairs (rankCode '' {π : Order P | report s π ∈ E}) ≤ reference s E + δ := by
  let A := {π : Order P | report s π ∈ E}
  apply (hs _ ((Set.toFinite A).image rankCode).measurableSet).trans
  apply add_le_add _ le_rfl
  rw [reference_apply]
  exact symmetrize _ A

/-- The ordinary one-game bound is the case of one requested game. -/
theorem joint (h : LocalError F ε) (hz : StartsZero F) (hq : VotingError F γ)
    (hs : tv (F.law pairs) (averaged (F.law pairs)) ≤ δ) (s : Finset (Plan P)) :
    ∃ μ : Measure (Reports s), IsProbabilityMeasure μ ∧
      (∀ v : ↥s, μ.map (fun r => r v) = F.law v.val) ∧
      tv μ (reference s) ≤
        (2*((s.card:ℝ≥0∞)+Fintype.card P)+3)*cost P ε + Fintype.card P*γ + δ := by
  let t := insert pairs s
  obtain ⟨Ω,inst,ρ,Y,pr,marg,err⟩ := common_order h hz hq t
  let read := fun a : Ω => fun v : ↥s => Y v.val a
  have sub : s ⊆ t := subset_insert _ _
  have m : Measurable read :=
    measurable_pi_iff.mpr fun v => (marg v.val (sub v.property)).1
  have : IsProbabilityMeasure (ρ.map read) :=
    (Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr pr
  refine ⟨ρ.map read,inferInstance,?_,tv_le_iff.mpr ?_⟩
  · intro v
    rw [Measure.map_map (measurable_pi_apply v) m]
    exact (marg v.val (sub v.property)).2
  intro E he
  let A := {π : Order P | report s π ∈ E}
  let B := rankCode '' A
  have mb : MeasurableSet B := ((Set.toFinite A).image rankCode).measurableSet
  have hp : pairs ∈ t := mem_insert_self _ _
  have p : ρ (Y pairs ⁻¹' B) ≤ reference s E + δ := by
    rw [←Measure.map_apply (marg pairs hp).1 mb,(marg pairs hp).2]
    exact rank_transfer (symmetry_iff.mpr hs) s E
  have subset : read ⁻¹' E ⊆ Y pairs ⁻¹' B ∪
      {a | ¬∃ π : Order P, ∀ v ∈ t, Y v a = marginal v π} := by
    intro a ha
    apply or_iff_not_imp_right.mpr
    intro ok
    obtain ⟨π,e⟩ := not_not.mp ok
    have out : report s π = read a := funext fun v => (e v.val (sub v.property)).symm
    refine ⟨π,show report s π ∈ E by rw [out]; exact ha,?_⟩
    exact (marginal_eq pairs π).symm.trans (e pairs hp).symm
  rw [Measure.map_apply m he]
  apply (measure_mono subset).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add p err).trans
  have c : (t.card : ℝ≥0∞) ≤ s.card + (1:ℝ≥0∞) := by
    exact_mod_cast card_insert_le (pairs (P:=P)) s
  calc
    _ ≤ reference s E + δ +
        ((2*((s.card:ℝ≥0∞)+1+Fintype.card P)+1)*cost P ε + Fintype.card P*γ) := by
      exact add_le_add le_rfl (add_le_add
        (mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left (add_le_add c le_rfl) zero_le) le_rfl)
          zero_le) le_rfl)
    _ = _ := by ring

#print axioms joint
end Bonus.Stability
