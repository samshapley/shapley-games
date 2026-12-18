module
public import Shapley.Uncertainty.Orders
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.BooleanAlgebra

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section
namespace OrderRisk

/-!
# Threshold games and cancellation with nonnegative marginal contributions

Every threshold pays a uniformly chosen player. The sum of the
first-arrival game and the excess-over-one game is additive. For two
players these are dual threshold games.
-/

variable {P : Type} [Fintype P] [DecidableEq P]

abbrev Slot (P : Type) [Fintype P] := Fin (Fintype.card P)

def threshold (k : Slot P) : Game P := fun S => if k.val < S.card then 1 else 0
def unit (i : P) : P → ℝ := fun j => if j = i then 1 else 0
def vector (v : Game P) (π : Order P) : P → ℝ := fun i => marginal v i π

omit [DecidableEq P] in
lemma size (π : Order P) (i : P) : (before i π).card = (π i).val := by
  have e : (before i π).image π = Iio (π i) := by
    ext k
    simp [before,←Equiv.eq_symm_apply]
  rw [←card_image_of_injective _ π.injective,e,Fin.card_Iio]

theorem threshold_vector (k : Slot P) (π : Order P) :
    vector (threshold k) π = unit (π.symm k) := by
  funext i
  have hi : i ∉ before i π := by simp [before]
  rw [vector,marginal,threshold,threshold,card_insert_of_notMem hi,size,unit]
  simp only [Equiv.eq_symm_apply]
  rcases lt_trichotomy k (π i) with lt|eq|gt
  · simp [lt.ne',lt,lt.le]
  · subst k; simp
  · simp [gt.ne,gt.not_ge,gt.not_gt]

/-- Equality of full vector laws, not just individual means. -/
theorem threshold_law (k : Slot P) (F : (P → ℝ) → ℝ) :
    (𝔼 π : Order P, F (vector (threshold k) π)) = 𝔼 i : P, F (unit i) := by
  let : Nonempty (Slot P) := ⟨k⟩
  have rank (l : Slot P) :
      (𝔼 π : Order P, F (unit (π.symm l))) = 𝔼 π : Order P, F (unit (π.symm k)) := by
    apply Fintype.expect_equiv ((Equiv.refl _).equivCongr (Equiv.swap l k))
    intro π
    simp
  have point (π : Order P) :
      (𝔼 l : Slot P, F (unit (π.symm l))) = 𝔼 i : P, F (unit i) :=
    Fintype.expect_equiv π.symm _ _ fun _ => rfl
  simp only [threshold_vector]
  calc
    _ = 𝔼 l : Slot P, 𝔼 π : Order P, F (unit (π.symm l)) := by
      simp only [rank,Fintype.expect_const]
    _ = 𝔼 π : Order P, 𝔼 l : Slot P, F (unit (π.symm l)) :=
      expect_comm _ _ (fun l (π : Order P) => F (unit (π.symm l)))
    _ = _ := by simp only [point,Fintype.expect_const]

/-- Another normalized pair works on every population of size at least two. -/
def anyPlayer : Game P := fun S => if S = ∅ then 0 else 1

omit [Fintype P] in
lemma additive_sum (S : Finset P) : anyPlayer S + surplus S = (S.card:ℝ) := by
  by_cases h : S = ∅
  · simp [h,anyPlayer,surplus,deficit]
  simp [anyPlayer,surplus,deficit,h]

lemma any_marginal (i : P) : marginal anyPlayer i = first i := by
  rw [←deficit_marginal]
  funext π
  have f (A : Finset P) : anyPlayer A = deficit A + 1 := by
    unfold anyPlayer deficit
    split <;> norm_num
  simp only [marginal,f,add_sub_add_right_eq_sub]

lemma surplus_marginal (i : P) : marginal surplus i = fun π => 1 - first i π := by
  funext π
  rw [←deficit_marginal]
  have e := congrFun (sum_marginal i) π
  simp only [marginal] at e ⊢
  linarith

lemma any_var (i : P) :
    uncertainty anyPlayer i = (1/(Fintype.card P:ℝ))*(1-1/(Fintype.card P:ℝ)) := by
  have e (π) : first i π ^ 2 = first i π := by unfold first; split <;> norm_num
  simp only [uncertainty,any_marginal,moments,e,first_mean]
  ring

theorem cancellation (i : P) :
    anyPlayer (∅ : Finset P) = 0 ∧ surplus (∅ : Finset P) = 0 ∧
    (∀ π, 0 ≤ marginal anyPlayer i π ∧ 0 ≤ marginal surplus i π) ∧
    uncertainty anyPlayer i = uncertainty surplus i ∧
    uncertainty (fun S => anyPlayer S + surplus S) i = 0 := by
  refine ⟨by simp [anyPlayer],by simp [surplus,deficit],?_,?_,?_⟩
  · intro π
    rw [any_marginal,surplus_marginal]
    unfold first
    by_cases h : (π i).val = 0 <;> norm_num [h]
  · rw [uncertainty,uncertainty,any_marginal,surplus_marginal,complement_V]
  have c : marginal (fun S => anyPlayer S + surplus S) i = fun _ => (1:ℝ) := by
    funext π
    have hi : i ∉ before i π := by simp [before]
    simp [marginal,additive_sum,card_insert_of_notMem hi]
  simp only [uncertainty,c,moments,Fintype.expect_const,sub_self]

theorem two_players (h : Fintype.card P = 2) (i : P) :
    (∀ S : Finset P, surplus S = if S = univ then 1 else 0) ∧
    (∀ S : Finset P, anyPlayer S = 1 - surplus (univ \ S)) ∧
    uncertainty anyPlayer i = 1/4 ∧ uncertainty surplus i = 1/4 ∧
    uncertainty (fun S => anyPlayer S + surplus S) i = 0 := by
  have spec (S : Finset P) : surplus S = if S = univ then 1 else 0 := by
    have a := additive_sum S
    by_cases e : S = univ
    · subst S
      have pos : (univ : Finset P) ≠ ∅ := ne_empty_of_mem (mem_univ i)
      norm_num [anyPlayer,h,pos] at a ⊢
      linarith
    rw [ite_eq_right e]
    by_cases z : S = ∅
    · simp [z,surplus,deficit]
    have lt := card_lt_card (ssubset_univ_iff.mpr e)
    rw [card_univ,h] at lt
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr z)
    simp [anyPlayer,z,show S.card = 1 by omega] at a
    linarith
  have a : uncertainty anyPlayer i = 1/4 := by rw [any_var,h]; norm_num
  have ⟨_,_,_,eq,z⟩ := cancellation i
  refine ⟨spec,?_,a,eq.symm.trans a,z⟩
  intro S
  have e : univ \ S = univ ↔ S = ∅ := by
    constructor
    · intro e
      ext j
      have hj : j ∈ univ \ S := e.symm ▸ mem_univ j
      simp [(mem_sdiff.mp hj).2]
    · rintro rfl; simp
  rw [spec,anyPlayer]
  simp only [e]
  split_ifs <;> norm_num

#print axioms threshold_law
#print axioms cancellation
#print axioms two_players
end OrderRisk
