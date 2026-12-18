module
public import Shapley.Uncertainty.Shapley

@[expose] public section
open scoped Classical
noncomputable section
namespace Risk.Balance

/-!
# When the elementary coefficient is sharp

Here m counts players other than the focal player. All computations
in the four rows use exact rational numbers and real square roots.
-/

def smaller (m : ℕ) := (q m - delta m)/2
def larger (m : ℕ) := (q m + delta m)/2

theorem masses {P : Type} [Fintype P] [DecidableEq P] (hp : 0 < Fintype.card P) :
    let l := measure P hp
    ∃ s, l.Balanced s ∧
      min (l.a s) (l.b s) = smaller (Fintype.card P) ∧
      max (l.a s) (l.b s) = larger (Fintype.card P) := by
  obtain ⟨s,hs,e⟩ := attained P hp
  refine ⟨s,hs,?_⟩
  have add := (measure P hp).masses s
  rw [z_mass] at add
  unfold smaller larger q
  rw [←e]
  rcases le_total ((measure P hp).a s) ((measure P hp).b s) with h|h
  · rw [min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> linarith
  · rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    constructor <;> linarith

lemma delta_le {m : ℕ} (hm : 0 < m) : delta m ≤ q m := by
  have hp : 0 < Fintype.card (Fin m) := by simpa
  obtain ⟨s,_,e⟩ := attained (Fin m) hp
  have a := (measure (Fin m) hp).masses s
  rw [z_mass,Fintype.card_fin] at a
  rw [Fintype.card_fin] at e
  unfold q
  rw [←e,←a]
  have u := (measure (Fin m) hp).a0 s
  have v := (measure (Fin m) hp).b0 s
  rw [abs_le]
  constructor <;> linarith

lemma interval {m : ℕ} (hm : 0 < m) : 0 < q m ∧ q m < 1 := by
  have a : (1:ℝ) < m+1 := by exact lt_add_of_pos_left _ (Nat.cast_pos.mpr hm)
  exact ⟨sub_pos.mpr (div_lt_self zero_lt_one a),sub_lt_self _ (by positivity)⟩

lemma base (m : ℕ) : 1-q m / (2-q m) = 2/((m:ℝ)+2) := by
  unfold q
  rw [show (2:ℝ)-(1-1/(m+1)) = (m+2)/(m+1) by field_simp; ring]
  field_simp
  ring

theorem ordinary {m : ℕ} (hm : 0 < m) (h : ¬∃ k : ℕ, m+1 = 2^k) :
    coefficient m = 2/((m:ℝ)+2) := by
  have ⟨p,u⟩ := interval hm
  rw [←base,coefficient,delta_power hm,ite_eq_right h]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,←div_pow]
  rw [Real.sqrt_sq (div_nonneg p.le (by linarith))]

theorem corrected {m : ℕ} (hm : 0 < m) (h : ∃ k : ℕ, m+1 = 2^k) :
    2/((m:ℝ)+2) < coefficient m := by
  have ⟨p,u⟩ := interval hm
  have d : 0 < delta m := by
    rw [delta_power hm,ite_eq_left h]
    exact div_pos zero_lt_one (Nat.cast_pos.mpr (units_pos _))
  have a := delta_le hm
  have g : q m ^ 2 < (2-q m)^2 := by nlinarith
  have t : delta m ^ 2 ≤ q m ^ 2 := pow_le_pow_left₀ d.le a _
  have b : 0 < 2-q m := by linarith
  rw [←base,coefficient,sub_lt_sub_iff_left,Real.sqrt_lt' (div_pos p b),div_pow]
  rw [div_lt_div_iff₀ (by linarith) (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_left g (pow_pos d 2)]

theorem sharp_exactly {m : ℕ} (hm : 0 < m) :
    coefficient m = 2/((m:ℝ)+2) ↔ ¬∃ k : ℕ, m+1 = 2^k :=
  ⟨fun e h => (corrected hm h).ne e.symm,ordinary hm⟩

def Row (m : ℕ) (x y elementary optimal : ℝ) : Prop :=
  smaller m = x ∧ larger m = y ∧ 2/((m:ℝ)+2) = elementary ∧ coefficient m = optimal

theorem table :
    Row 1 0 (1/2) (2/3) 1 ∧
    Row 2 (1/3) (1/3) (1/2) (1/2) ∧
    Row 3 (1/3) (5/12) (2/5) (1-Real.sqrt (5/14)) ∧
    Row 4 (2/5) (2/5) (1/3) (1/3) := by
  have a : L 1 = 1 := by decide
  have b : L 2 = 2 := by decide
  have c : L 3 = 3 := by decide
  have d : L 4 = 12 := by decide
  have s : Real.sqrt (1/4) = 1/2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have t : Real.sqrt (4/9) = 2/3 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  norm_num [Row,smaller,larger,coefficient,q,delta,units,a,b,c,d,s,t]

#print axioms masses
#print axioms sharp_exactly
#print axioms table
end Risk.Balance
