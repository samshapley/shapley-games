module
public import Shapley.Bonus.Lower
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
open MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section
namespace Bonus.Stability

/-!
# The distance and the symmetrization in the paper

We take the supremum of absolute probability discrepancies. This is
the convention with maximum one. The symmetrized measure is the actual
average of the pushforwards under all permutations of player labels.
-/

section Distance
variable {X : Type} [MeasurableSpace X]

def tv (μ ν : Measure X) : ℝ≥0∞ :=
  ⨆ E : Set X, ⨆ _ : MeasurableSet E, ENNReal.ofReal |μ.real E - ν.real E|

variable {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma difference (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : Set X) : ENNReal.ofReal (μ.real E - ν.real E) = μ E - ν E := by
  rw [ENNReal.ofReal_sub _ measureReal_nonneg,Measure.real,Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma discrepancy {δ : ℝ≥0∞} (h : tv μ ν ≤ δ) (E : Set X) (he : MeasurableSet E) :
    μ E ≤ ν E + δ := by
  rw [←tsub_le_iff_left,←difference]
  apply le_trans _ h
  unfold tv
  exact le_iSup_of_le E (le_iSup_of_le he (ENNReal.ofReal_le_ofReal (le_abs_self _)))

lemma tv_le_iff {δ : ℝ≥0∞} : tv μ ν ≤ δ ↔
    ∀ E : Set X, MeasurableSet E → μ E ≤ ν E + δ := by
  refine ⟨discrepancy,?_⟩
  intro h
  apply iSup_le
  intro E
  apply iSup_le
  intro he
  rcases le_total (ν.real E) (μ.real E) with a|a
  · rw [abs_of_nonneg (sub_nonneg.mpr a),difference,tsub_le_iff_left]
    exact h E he
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr a),difference,tsub_le_iff_left]
  have z := prob_compl_eq_one_sub (μ:=ν) he.compl
  rw [compl_compl] at z
  rw [z,tsub_le_iff_right]
  calc
    1 = μ E + μ Eᶜ := by rw [measure_add_measure_compl he,measure_univ]
    _ ≤ μ E + (ν Eᶜ + δ) := add_le_add le_rfl (h _ he.compl)
    _ = _ := by ac_rfl

lemma at_most_one : tv μ ν ≤ 1 := by
  apply tv_le_iff.mpr
  intro E _
  exact (prob_le_one (μ:=μ)).trans (le_add_self)

end Distance

variable {P : Type} [Fintype P] [DecidableEq P] {F : Rule P} {ε γ δ : ℝ≥0∞}

lemma permutation_total (P : Type) [Fintype P] [DecidableEq P] :
    (∑ _ : Equiv.Perm P, uniform P) = 1 := by
  apply Eq.trans _ (uniform_total P)
  exact Fintype.sum_equiv ((Equiv.refl P).equivCongr (Fintype.equivFin P)) _ _ fun _ => rfl

def averaged (μ : Measure (Pay P)) : Measure (Pay P) :=
  ∑ e : Equiv.Perm P, uniform P • μ.map (fun x => x ∘ e)

lemma averaged_apply (μ : Measure (Pay P)) (E : Set (Pay P)) (he : MeasurableSet E) :
    averaged μ E = ∑ e : Equiv.Perm P, uniform P * μ ((fun x => x ∘ e) ⁻¹' E) := by
  rw [averaged,Measure.finsetSum_apply]
  apply sum_congr rfl
  intro e _
  have m : Measurable (fun x : Pay P => x ∘ e) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply m he]

instance averaged_prob (μ : Measure (Pay P)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (averaged μ) := by
  constructor
  rw [averaged_apply _ _ MeasurableSet.univ]
  simpa using permutation_total P

theorem symmetry_iff : SymmetryError F δ ↔ tv (F.law pairs) (averaged (F.law pairs)) ≤ δ := by
  rw [tv_le_iff]
  unfold SymmetryError
  exact forall_congr' fun E => forall_congr' fun h => by rw [averaged_apply _ _ h]

lemma zero_voting (h : Voting F) : VotingError F 0 := fun k => (ae_iff.mp (h k)).le

lemma zero_symmetry (h : Symmetric F) : SymmetryError F 0 := by
  intro E _
  unfold Symmetric at h
  simp only [h,←sum_mul,permutation_total,one_mul,add_zero,le_refl]

/-- Proposition 3 with the exact displayed constant and the paper's TV convention. -/
theorem variation (localTest : LocalError F ε) (hz : StartsZero F) (hq : VotingError F γ)
    (hs : tv (F.law pairs) (averaged (F.law pairs)) ≤ δ) (v : Plan P) :
    tv (F.law v) ((randomOrder P).law v) ≤ min 1
      ((2*(Fintype.card P : ℝ≥0∞)+5) *
        (((2^Fintype.card P - 1 : ℕ) : ℝ≥0∞)*ε) + Fintype.card P*γ + δ) := by
  rw [←team_card P]
  apply le_min at_most_one
  exact tv_le_iff.mpr (fun E he => (stability localTest hz hq (symmetry_iff.mpr hs) v E he).1)

theorem attained (n : 8 ≤ Fintype.card P) (ε : ℝ≥0∞) :
    ∃ (F : Rule P) (z : Plan P), StartsZero F ∧ Voting F ∧ Symmetric F ∧ LocalError F ε ∧
      tv (F.law z) ((randomOrder P).law z) =
        min 1 (((Fintype.card P / 8 * 2^(Fintype.card P-3) : ℕ) : ℝ≥0∞)*ε) := by
  obtain ⟨G,g,q,s,l,upper,v,E,he,a,b⟩ := Sharpness.sharpness n ε
  refine ⟨G,v,g,q,s,l,?_⟩
  rw [←Sharpness.count]
  refine le_antisymm (tv_le_iff.mpr (fun A hA => (upper _ A hA).1)) ?_
  have e := discrepancy (μ:=G.law v) (ν:=(randomOrder P).law v) le_rfl _ he
  rwa [a,b,zero_add] at e

#print axioms symmetry_iff
#print axioms variation
#print axioms attained
end Bonus.Stability
