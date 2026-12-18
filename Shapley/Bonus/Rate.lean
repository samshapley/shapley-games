module
public import Shapley.Bonus.Variation

@[expose] public section
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace Bonus.Stability

/-!
# A uniform rate for the worst error

Only the local comparisons are relaxed. The supremum is over all rules
that still satisfy the other three tests exactly, then over all games.
Both estimates include the regime where the optimal universal bound is one.
-/

variable {P : Type} [Fintype P] [DecidableEq P]

def passes (F : Rule P) (ε : ℝ≥0∞) : Prop :=
  LocalError F ε ∧ StartsZero F ∧ Voting F ∧ Symmetric F

def worst (P : Type) [Fintype P] [DecidableEq P] (ε : ℝ≥0∞) :=
  ⨆ F : Rule P, ⨆ _ : passes F ε, ⨆ v, tv (F.law v) ((randomOrder P).law v)

def lowerFactor (n : ℕ) := n/8 * 2^(n-3)
def upperFactor (n : ℕ) := (2*n+5) * (2^n-1)
def scale (n : ℕ) := n * 2^n

theorem bounds (h : 8 ≤ Fintype.card P) (ε : ℝ≥0∞) :
    min 1 ((lowerFactor (Fintype.card P):ℝ≥0∞)*ε) ≤ worst P ε ∧
      worst P ε ≤ min 1 ((upperFactor (Fintype.card P):ℝ≥0∞)*ε) := by
  refine ⟨?_,iSup_le ?_⟩
  · obtain ⟨F,z,a,b,c,d,e⟩ := attained h ε
    unfold worst
    exact le_iSup_of_le F (le_iSup_of_le (show passes F ε from ⟨d,a,b,c⟩)
      (le_iSup_of_le z e.ge))
  intro F
  apply iSup_le
  rintro ⟨l,z,q,s⟩
  apply iSup_le
  intro v
  have a := variation l z (zero_voting q) (symmetry_iff.mp (zero_symmetry s)) v
  simpa only [upperFactor,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,mul_zero,add_zero,
    mul_assoc] using a

lemma factors {n : ℕ} (h : 8 ≤ n) :
    scale n ≤ 120 * lowerFactor n ∧ upperFactor n ≤ 3 * scale n := by
  constructor
  · have a : n*8 ≤ 120*(n/8) := by omega
    have b := Nat.mul_le_mul_right (2^(n-3)) a
    unfold scale lowerFactor
    have c : (2:ℕ)^n = 8*2^(n-3) := by
      rw [show 8 = (2:ℕ)^3 by decide,←pow_add,Nat.add_sub_of_le (by omega : 3 ≤ n)]
    rw [c,←mul_assoc,←mul_assoc]
    exact b
  unfold upperFactor scale
  rw [←mul_assoc]
  exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)

/-- The worst error is bounded above and below by constant multiples of
n * 2^n * ε, truncated at one. The numerical constants are not optimized. -/
theorem growth (h : 8 ≤ Fintype.card P) (ε : ℝ≥0∞) :
    min 1 (((scale (Fintype.card P):ℝ≥0∞)/120)*ε) ≤ worst P ε ∧
      worst P ε ≤ min 1 (3*(scale (Fintype.card P):ℝ≥0∞)*ε) := by
  have a : (scale (Fintype.card P):ℝ≥0∞)/120 ≤ lowerFactor (Fintype.card P) := by
    rw [ENNReal.div_le_iff' (by norm_num) (by finiteness)]
    exact_mod_cast (factors h).1
  have b : (upperFactor (Fintype.card P):ℝ≥0∞) ≤ 3*(scale (Fintype.card P):ℝ≥0∞) := by
    exact_mod_cast (factors h).2
  have ⟨l,u⟩ := bounds h ε
  exact ⟨le_trans (min_le_min le_rfl (mul_le_mul_of_nonneg_right a zero_le)) l,
    u.trans (min_le_min le_rfl (mul_le_mul_of_nonneg_right b zero_le))⟩

theorem saturation (h : 8 ≤ Fintype.card P) {ε : ℝ≥0∞}
    (large : 1 ≤ (lowerFactor (Fintype.card P):ℝ≥0∞)*ε) : worst P ε = 1 := by
  obtain ⟨l,u⟩ := bounds h ε
  rw [min_eq_left large] at l
  exact le_antisymm (u.trans (min_le_left _ _)) l

#print axioms bounds
#print axioms growth
#print axioms saturation
end Bonus.Stability
