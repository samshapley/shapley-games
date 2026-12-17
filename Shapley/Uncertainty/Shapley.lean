module
public import Shapley.Uncertainty.Realization
public import Shapley.Uncertainty.Balance
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Risk.Balance

/-! # The sharp coefficient for the standard Shapley predecessor law -/

variable {P : Type} [Fintype P] [DecidableEq P]

def units (m : ℕ) : ℕ := (m+1)*L m

lemma units_pos (m : ℕ) : 0 < units m := Nat.mul_pos (by omega) (Lpos m)

lemma row_sum (P : Type) [Fintype P] [DecidableEq P] :
    ∑ S : Finset P, w (Fintype.card P) S.card = units (Fintype.card P) := by
  rw [←Finset.powerset_univ, Finset.sum_powerset, card_univ]
  let m := Fintype.card P
  calc
    _ = ∑ _ ∈ range (m+1), L m := by
      apply sum_congr rfl
      intro k hk
      rw [Finset.sum_powersetCard _ _ (w m), card_univ,smul_eq_mul,mul_comm]
      exact complete (Nat.le_of_lt_succ (mem_range.mp hk))
    _ = _ := by simp [units,m]

def measure (P : Type) [Fintype P] [DecidableEq P] (hp : 0 < Fintype.card P) :
    Risk.Law (Finset P) where
  p S := (w (Fintype.card P) S.card : ℝ) / units (Fintype.card P)
  z := ∅
  nonneg S := by positivity
  total := by
    rw [←Finset.sum_div,←Nat.cast_sum,row_sum]
    exact div_self (by exact_mod_cast (units_pos (Fintype.card P)).ne')
  pos := by
    have hl := Lpos (Fintype.card P)
    have hu := units_pos (Fintype.card P)
    simp only [card_empty,w,Nat.choose_zero_right,Nat.div_one]
    positivity
  lt := by
    have hl := Lpos (Fintype.card P)
    have hu := units_pos (Fintype.card P)
    simp only [card_empty,w,Nat.choose_zero_right,Nat.div_one]
    rw [div_lt_one (by positivity)]
    exact_mod_cast (show L (Fintype.card P) < units (Fintype.card P) by
      unfold units
      rw [add_mul,one_mul]
      exact lt_add_of_pos_left _ (Nat.mul_pos hp hl))

variable (hp : 0 < Fintype.card P)

/-- The mass of an individual coalition in the uniform predecessor-size formula. -/
lemma mass (S : Finset P) : (measure P hp).p S =
    1 / (((Fintype.card P:ℝ)+1) * (Fintype.card P).choose S.card) := by
  have e := complete (m:=Fintype.card P) (card_le_univ S)
  have h := Lpos (Fintype.card P)
  have w0 := Nat.choose_pos (card_le_univ S)
  simp only [measure,units,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  exact_mod_cast e

lemma z_mass : (measure P hp).p (measure P hp).z = 1/((Fintype.card P:ℝ)+1) := by
  rw [mass]
  simp [measure]

def volume (s : Finset P → Bool) : ℕ :=
  ∑ S : Finset P, if S = ∅ then 0 else if s S then w (Fintype.card P) S.card else 0

lemma volume_eq (s : Finset P → Bool) :
    (measure P hp).a s = (volume s:ℝ)/units (Fintype.card P) := by
  simp only [Risk.Law.a,Risk.Law.E,Risk.Law.I,measure,volume,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro T _
  by_cases e : T = ∅
  · simp [e]
  by_cases b : s T = true <;> simp [e,b]

/-- Realize the integer choice level by level. -/
lemma realize_split (P : Type) [Fintype P] [DecidableEq P] :
    ∃ s : Finset P → Bool, volume s = Fintype.card P * L (Fintype.card P) / 2 := by
  let m := Fintype.card P
  obtain ⟨f,hf,eq⟩ := split m
  have card (k) : f k ≤ (univ.powersetCard k : Finset (Finset P)).card := by
    rw [card_powersetCard, card_univ]
    exact hf k
  choose F sub cnt using fun k => exists_subset_card_eq (card k)
  refine ⟨fun S => decide (S ∈ F S.card),?_⟩
  unfold volume
  rw [← Finset.powerset_univ, Finset.sum_powerset, card_univ]
  change (∑ k ∈ range (m+1), ∑ S ∈ (univ : Finset P).powersetCard k,
    if S = ∅ then 0 else if decide (S ∈ F S.card) then w m S.card else 0) = m*L m/2
  have e : range (m+1) = insert 0 (Icc 1 m) := by ext; simp; omega
  rw [e, sum_insert (by simp), powersetCard_zero, sum_singleton,ite_eq_left rfl,zero_add,←eq]
  apply sum_congr rfl
  intro k hk
  have h0 := (mem_Icc.mp hk).1
  calc
    _ = ∑ S ∈ (univ : Finset P).powersetCard k, if S ∈ F k then w m k else 0 := by
      apply sum_congr rfl
      intro S hS
      have hs := (mem_powersetCard.mp hS).2
      have ne : S ≠ ∅ := by intro he; simp [he] at hs; omega
      simp [hs,ne]
    _ = _ := by
      rw [←sum_filter,show (univ.powersetCard k).filter (· ∈ F k) = F k from by
            ext; simp; exact fun h => (mem_powersetCard.mp (sub k h)).2,
          sum_const,smul_eq_mul,cnt,mul_comm]

lemma dist_real (x y : ℕ) :
    |(x:ℝ)-y| = (Nat.dist x y:ℝ) := by
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),
      Nat.dist_eq_sub_of_le h,Nat.cast_sub h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),
      Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h]

lemma imbalance (s : Finset P → Bool) :
    let l := measure P hp
    |l.a s-l.b s| =
      (gap (Fintype.card P) (volume s):ℝ) / units (Fintype.card P) := by
  dsimp only
  let m := Fintype.card P
  let l := measure P hp
  have e : l.a s - l.b s =
      (((2 * volume s:ℕ):ℝ) - ((m * L m:ℕ):ℝ)) / units m := by
    rw [show l.a s - l.b s = 2*l.a s - (1-l.p l.z) by linarith [l.masses s]]
    unfold l m
    rw [volume_eq,z_mass]
    have h := Lpos (Fintype.card P)
    unfold units
    push_cast
    field_simp
    ring
  rw [e,abs_div,dist_real,abs_of_nonneg (Nat.cast_nonneg _)]
  rfl


/-- Minimal imbalance measured in probability units. -/
def delta (m : ℕ) : ℝ := (((m * L m) % 2 : ℕ):ℝ) / units m

lemma delta_power {m : ℕ} (hm : 0 < m) :
    delta m = if ∃ q : ℕ, m+1 = 2^q then 1/(units m:ℝ) else 0 := by
  unfold delta
  split
  · rename_i e
    simp [(exceptional hm).mpr e]
  · rename_i ne
    have no := mt (exceptional hm).mp ne
    simp [show m * L m % 2 = 0 by omega]

lemma attained (P : Type) [Fintype P] [DecidableEq P] (hp : 0 < Fintype.card P) :
    ∃ s, (measure P hp).Balanced s ∧
      |(measure P hp).a s - (measure P hp).b s| = delta (Fintype.card P) := by
  obtain ⟨s,he⟩ := realize_split P
  let m := Fintype.card P
  have best : gap m (volume s) = m*L m%2 := by
    unfold gap Nat.dist m
    omega
  refine ⟨s,?_,?_⟩
  · intro t
    apply sq_le_sq.mpr
    rw [imbalance,imbalance]
    have least (n y : ℕ) : n%2 ≤ Nat.dist (2*y) n := by
      unfold Nat.dist
      omega
    have bound : gap m (volume s) ≤ gap m (volume t) := by
      rw [best]
      exact least (m*L m) (volume t)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr bound) (by positivity)
  · rw [imbalance]
    exact congrArg (fun n : ℕ => (n:ℝ)/units m) best

def q (m : ℕ) := 1 - 1/((m:ℝ)+1)
def coefficient (m : ℕ) :=
  1 - Real.sqrt (((q m)^2 - (delta m)^2) / ((2-q m)^2 - (delta m)^2))

lemma ratio_identity (x y q d : ℝ) (add : x+y=q) (sub : |x-y|=d) :
    (x*y)/((1-x)*(1-y)) = (q^2-d^2)/((2-q)^2-d^2) := by
  rw [←add,←sub,sq_abs,show (x+y)^2-(x-y)^2 = 4*(x*y) by ring,
      show (2-(x+y))^2-(x-y)^2 = 4*((1-x)*(1-y)) by ring]
  exact (mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)).symm

/-- The finite-game coefficient, with m other players and one focal player.
See mass for the individual atom formula and delta_power for the exception. -/
theorem sharp_shapley :
    IsGreatest {C | (measure P hp).GameBound C} (coefficient (Fintype.card P)) := by
  obtain ⟨s,hs,e⟩ := attained P hp
  have h := (measure P hp).sharp_games rfl hs
  have sum := (measure P hp).masses s
  rw [z_mass] at sum
  unfold Law.rho at h
  rw [ratio_identity _ _ (q (Fintype.card P)) _ sum e] at h
  exact h

#print axioms sharp_shapley
#print axioms delta_power
end Risk.Balance
