module
public import Shapley.Bonus.Orders
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Bonus.Parity

/-!
# Symmetry of the individual distributions does not identify an order law

For each focal player, pair the orders by swapping two ranks that lie on
the same side of that player. The law with relative weights 3 and 1 for
the two parities has full support. It has the same expectation as the
uniform law for every test of one player's contribution in every game.
-/

variable {P : Type} [Fintype P]

def leftRank (h : 4 ≤ Fintype.card P) (r : Rank P) : Rank P :=
  if r.val < 2 then ⟨2,by omega⟩ else ⟨0,by omega⟩

def rightRank (h : 4 ≤ Fintype.card P) (r : Rank P) : Rank P :=
  if r.val < 2 then ⟨3,by omega⟩ else ⟨1,by omega⟩

variable (h : 4 ≤ Fintype.card P) (i : P)
include h

lemma distinct (r : Rank P) : leftRank h r ≠ rightRank h r := by
  unfold leftRank rightRank
  split <;> simp

def flip (π : Order P) : Order P :=
  π.trans (Equiv.swap (leftRank h (π i)) (rightRank h (π i)))

lemma fixed (π : Order P) : flip h i π i = π i := by
  simp only [flip,Equiv.trans_apply,Equiv.swap_apply_def,leftRank,rightRank,Fin.ext_iff]
  split_ifs <;> simp_all only <;> omega

lemma fixed_prior (π : Order P) : prior (flip h i π) i = prior π i := by
  ext j
  simp only [prior,mem_filter,mem_univ,true_and,fixed]
  simp only [flip,Equiv.trans_apply,Equiv.swap_apply_def,leftRank,rightRank,
    Fin.ext_iff,Fin.lt_def]
  split_ifs <;> simp_all only <;> omega

lemma twice (π : Order P) : flip h i (flip h i π) = π := by
  apply Equiv.ext
  intro j
  change Equiv.swap (leftRank h (flip h i π i)) (rightRank h (flip h i π i))
    (flip h i π j) = π j
  rw [fixed]
  exact Equiv.swap_apply_self _ _ _

def parity (π : Order P) : ℝ :=
  ((Equiv.Perm.sign ((Fintype.equivFin P).symm.trans π) : ℤˣ) : ℤ)

omit h in
lemma either (π : Order P) : parity π = 1 ∨ parity π = -1 := by
  unfold parity
  rcases Int.units_eq_one_or (Equiv.Perm.sign ((Fintype.equivFin P).symm.trans π))
    with e|e <;> simp [e]

lemma negate (π : Order P) : parity (flip h i π) = -parity π := by
  let e : Equiv.Perm (Rank P) := (Fintype.equivFin P).symm.trans π
  let t := Equiv.swap (leftRank h (π i)) (rightRank h (π i))
  have ht : Equiv.Perm.sign t = -1 := Equiv.Perm.sign_swap (distinct h _)
  change (((Equiv.Perm.sign (e.trans t) : ℤˣ) : ℤ) : ℝ) =
    -(((Equiv.Perm.sign e : ℤˣ) : ℤ) : ℝ)
  rw [Equiv.Perm.sign_trans,ht]
  simp

variable [DecidableEq P]

lemma cancel (f : Finset P → ℝ) :
    ∑ π : Order P, parity π*f (prior π i) = 0 := by
  let e : Equiv.Perm (Order P) := ⟨flip h i,flip h i,twice h i,twice h i⟩
  have a := Equiv.sum_comp e (fun π => parity π*f (prior π i))
  simp only [e,Equiv.coe_fn_mk,negate,fixed_prior,neg_mul,sum_neg_distrib] at a
  linarith

def mass (a : ℝ) (π : Order P) : ℝ :=
  (1+a*parity π) / Fintype.card (Order P)

/-- Any tilt by parity leaves every predecessor statistic unchanged. -/
theorem same (a : ℝ) (f : Finset P → ℝ) :
    ∑ π : Order P, mass a π*f (prior π i) =
      (∑ π : Order P, f (prior π i)) / Fintype.card (Order P) := by
  simp only [mass,div_mul_eq_mul_div,add_mul,one_mul,mul_assoc,← sum_div,sum_add_distrib,
    ← mul_sum,cancel h i,mul_zero,add_zero]

theorem individual (a : ℝ) (v : Plan P) (f : ℝ → ℝ) :
    ∑ π : Order P, mass a π*f (marginal v π i) =
      (∑ π : Order P, f (marginal v π i)) / Fintype.card (Order P) :=
  same h i a (fun S => f (worth v (insert i S) - worth v S))

/-- Full support, total one, and unequal probabilities of orders. -/
theorem witness :
    (∀ π : Order P, 0 < mass (1/2) π) ∧
    (∑ π : Order P, mass (1/2) π) = 1 ∧
    ∃ π τ : Order P, mass (1/2) π ≠ mass (1/2) τ := by
  let e : Order P := Fintype.equivFin P
  have hp : 0 < (Fintype.card (Order P) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card P by omega)
  refine ⟨fun π => div_pos ?_ hp,?_,e,flip h j e,?_⟩
  · rcases either π with p|p <;> rw [p] <;> norm_num
  · simpa [hp.ne'] using same h j (1/2) (fun _ => 1)
  · unfold mass
    rw [negate]
    intro e'
    have a := (div_left_inj' hp.ne').mp e'
    rcases either e with p|p <;> linarith

#print axioms witness
#print axioms individual
end Bonus.Parity
