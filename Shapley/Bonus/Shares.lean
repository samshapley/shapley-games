module
public import Shapley.Bonus.Relabel
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Bonus.Shares

/-!
# Why the two lotteries agree in the mean

A distribution on selectors can be highly dependent. If relabeling
players is implemented by a permutation of equally likely draws, each
member of a team has an equal chance of receiving its dividend.
The average is therefore the sum of the player's equal shares.
-/

variable {P X : Type} [Fintype X]

def Invariant (s : X → Selector P) : Prop :=
  ∀ e : Equiv.Perm P, ∃ φ : Equiv.Perm X, ∀ x, s (φ x) = Label.choices e (s x)

lemma orders [Fintype P] : Invariant (last (P:=P)) :=
  fun e => ⟨Label.order e, Label.last_equivariant e⟩

lemma all_selectors : Invariant (id : Selector P → Selector P) :=
  fun e => ⟨Label.choices e,fun _ => rfl⟩

variable [DecidableEq P]

def part (s : X → Selector P) (T : Team P) (a : ℝ) (i : P) :=
  𝔼 x, if i = (s x T).val then a else 0

lemma symmetric {s : X → Selector P} (h : Invariant s) (T : Team P)
    (a : ℝ) (i j : ↥T.val) : part s T a i.val = part s T a j.val := by
  let e := Equiv.swap i.val j.val
  obtain ⟨φ,hφ⟩ := h e
  apply Fintype.expect_equiv φ
  intro x
  have eq : (s (φ x) T).val = e (s x T).val := by
    have p := Label.choices_apply e (s x) T
    rw [show Label.team e T = T from Label.swap_team T i j] at p
    rw [hφ]
    exact p
  rw [eq,show j.val = e i.val from (Equiv.swap_apply_left _ _).symm]
  simp only [e.injective.eq_iff]

variable [Nonempty X]

lemma equal_share {s : X → Selector P} (h : Invariant s) (T : Team P)
    (a : ℝ) (i : P) :
    part s T a i = if i ∈ T.val then a / T.val.card else 0 := by
  by_cases hi : i ∈ T.val
  · rw [ite_eq_left hi]
    have pos : 0 < (T.val.card : ℝ) := by exact_mod_cast card_pos.mpr T.property
    apply (eq_div_iff pos.ne').mpr
    have e : ∑ j ∈ T.val, part s T a j = a := by
      unfold part
      rw [←expect_sum_comm]
      have q (x : X) : (∑ j ∈ T.val, if j = (s x T).val then a else 0) = a := by
        simp [(s x T).property]
      simp_rw [q]
      exact Fintype.expect_const _
    calc
      _ = ∑ _ ∈ T.val, part s T a i := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ = ∑ j ∈ T.val, part s T a j := sum_congr rfl fun j hj =>
        symmetric h T a ⟨i,hi⟩ ⟨j,hj⟩
      _ = _ := e
  · rw [ite_eq_right hi]
    apply expect_eq_zero
    intro x _
    exact ite_eq_right (fun d : i = (s x T).val => hi (d.symm ▸ (s x T).property))

variable [Fintype P]

def shapley (v : Plan P) (i : P) :=
  ∑ T : Team P, if i ∈ T.val then v T / T.val.card else 0

/-- A common expression for the mean in both experiments. -/
theorem mean {s : X → Selector P} (h : Invariant s) (v : Plan P) (i : P) :
    (𝔼 x, award v (s x) i) = shapley v i := by
  simp only [award,Finset.sum_apply,Pi.single_apply,expect_sum_comm,shapley]
  exact sum_congr rfl fun T _ => equal_share h T (v T) i

theorem marginal_mean (v : Plan P) (i : P) :
    (𝔼 π : Order P, marginal v π i) = shapley v i := by
  let : Nonempty (Order P) := ⟨Fintype.equivFin P⟩
  simp only [marginal_eq]
  exact mean orders v i

theorem selector_mean (v : Plan P) (i : P) :
    (𝔼 σ : Selector P, award v σ i) = 𝔼 π : Order P, marginal v π i := by
  rw [marginal_mean]
  exact mean all_selectors v i

theorem linear (v w : Plan P) (a b : ℝ) :
    shapley (a • v + b • w) = a • shapley v + b • shapley w := by
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,shapley,Finset.mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro T _
  split <;> ring

theorem efficiency (v : Plan P) : ∑ i, shapley v i = worth v univ := by
  let : Nonempty (Order P) := ⟨Fintype.equivFin P⟩
  simp only [←marginal_mean,marginal_eq,←expect_sum_comm,efficient,Fintype.expect_const]

#print axioms marginal_mean
#print axioms selector_mean
#print axioms linear
#print axioms efficiency
end Bonus.Shares
