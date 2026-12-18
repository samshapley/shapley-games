module
public import Shapley.Bonus.Middle

@[expose] public section
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace Bonus.Games

/-!
# Exact error threshold for all individual payment probabilities

All amounts are read without displacement. Each reported mass can
differ from its true probability by at most r. Even requiring the
reported table to come from one joint probability law does not improve
the threshold. This is an adversarial bound, without a sampling model.
-/

variable {P : Type} [Fintype P] [DecidableEq P] {r : ℝ}

def halfway (v w : Game P) : Measure (Pay P) :=
  ((1:ℝ≥0∞)/2) • (canonical P).law v + ((1:ℝ≥0∞)/2) • (canonical P).law w

lemma halfway_probability (v w : Game P) : IsProbabilityMeasure (halfway v w) := by
  constructor
  simp only [halfway,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one,
    ENNReal.add_halves]

lemma halfway_value (v w : Game P) (i : P) (z : ℝ) :
    frequencies (halfway v w) i z = (observed v i z + observed w i z)/2 := by
  unfold frequencies halfway
  have fin (u : Game P) :
      (((1:ℝ≥0∞)/2) • (canonical P).law u) {x | x i = z} ≠ ∞ := by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
  rw [measureReal_add_apply (fin v) (fin w),measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply]
  change (1/2:ℝ≥0∞).toReal * observed v i z + (1/2:ℝ≥0∞).toReal * observed w i z = _
  norm_num
  ring

/-- Below the threshold every consistent game belongs to the correct
duality class, including a candidate that need not itself be generic. -/
def Identifies (P : Type) [Fintype P] [DecidableEq P] (r : ℝ) : Prop :=
  ∀ v w : Game P, Generic v → ∀ μ : Measure (Pay P), IsProbabilityMeasure μ →
    Fits v (frequencies μ) r → Fits w (frequencies μ) r → Same v w

/-- At the endpoint there are two generic candidates and an actual
joint measure whose table is compatible with both of them. -/
theorem ambiguity [Nonempty P] (large : least (Fintype.card P) ≤ 2*r) :
    ∃ (v w : Game P) (μ : Measure (Pay P)), Generic v ∧ Generic w ∧ ¬ Same v w ∧
      IsProbabilityMeasure μ ∧ Fits v (frequencies μ) r ∧ Fits w (frequencies μ) r := by
  obtain ⟨v,w,g,h,ne,a⟩ := hard_pair P
  refine ⟨v,w,halfway v w,g,h,ne,halfway_probability v w,?_,?_⟩
  · intro i z
    rw [halfway_value]
    have b := abs_le.mp (a i z)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro i z
  rw [halfway_value]
  have b := abs_le.mp (a i z)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem radius (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] (r : ℝ) :
    Identifies P r ↔ r < least (Fintype.card P)/2 := by
  constructor
  · intro h
    by_contra le
    obtain ⟨v,w,μ,g,_,ne,p,a,b⟩ := ambiguity (P:=P) (r:=r) (by linarith)
    exact ne (h v w g μ p a b)
  intro small v w g μ _ a b
  exact identify g a b (by linarith)

theorem four_player (r : ℝ) : Identifies (Fin 4) r ↔ r < 1/24 := by
  rw [radius]
  norm_num [least,Nat.choose]

#print axioms ambiguity
#print axioms radius
#print axioms four_player
end Bonus.Games
