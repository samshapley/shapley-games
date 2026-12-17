module
public import Shapley.Uncertainty.Shapley
public import Mathlib.Combinatorics.SetFamily.FourFunctions

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Risk.Balance
variable {P : Type} [Fintype P] [DecidableEq P]

lemma fac {a c : ℕ} (r : ℕ) (h : a ≤ c) :
    (a+r).factorial * c.factorial ≤ a.factorial * (c+r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ,Nat.add_succ, Nat.factorial_succ (a+r),Nat.factorial_succ (c+r)]
    calc
      _ = (a+r+1)*((a+r).factorial*c.factorial) := by ring
      _ ≤ (c+r+1)*(a.factorial*(c+r).factorial) := Nat.mul_le_mul (by omega) ih
      _ = _ := by ring

lemma spread {a b c d : ℕ} (ha : a ≤ b) (hc : a ≤ c) (sum : a+d = b+c) :
    b.factorial*c.factorial ≤ a.factorial*d.factorial := by
  have e := fac (b-a) hc
  rwa [show a+(b-a) = b by omega,show c+(b-a) = d by omega] at e

def factor (m k : ℕ) := k.factorial * (m-k).factorial

lemma log_super {a b c d m : ℕ} (ha : a ≤ b) (hc : a ≤ c) (sum : a+d = b+c) (hd : d ≤ m) :
    factor m b * factor m c ≤ factor m a * factor m d := by
  have e := spread (a:=m-d) (b:=m-b) (c:=m-c) (d:=m-a) (by omega) (by omega) (by omega)
  unfold factor
  rw [mul_mul_mul_comm,mul_mul_mul_comm a.factorial]
  rw [mul_comm (m-d).factorial] at e
  exact Nat.mul_le_mul (spread ha hc sum) e

variable (hp : 0 < Fintype.card P)

lemma mass_fac (A : Finset P) :
    (measure P hp).p A = (factor (Fintype.card P) A.card : ℝ) /
      (((Fintype.card P : ℝ)+1) * (Fintype.card P).factorial) := by
  have h := card_le_univ A
  have c := Nat.choose_pos h
  have f := Nat.factorial_pos (Fintype.card P)
  have eq : (Fintype.card P).choose A.card * factor (Fintype.card P) A.card =
      (Fintype.card P).factorial := by
    rw [factor,←mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial h
  rw [mass]
  field_simp
  exact_mod_cast eq.symm

lemma positive_association (A B : Finset P) :
    let l := measure P hp
    l.p A*l.p B ≤ l.p (A ⊓ B) * l.p (A ⊔ B) := by
  dsimp only
  simp only [mass_fac, div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have e := log_super (card_le_card (inter_subset_left (s₁:=A) (s₂:=B)))
    (card_le_card (inter_subset_right (s₁:=A) (s₂:=B)))
    (card_inter_add_card_union A B) (card_le_univ _)
  exact_mod_cast e

/-- Convex games have increasing marginal contributions. The proof uses
the FKG inequality on the Boolean lattice and log-supermodularity of mass. -/
theorem increasing (f g : Finset P → ℝ) (hf : Monotone f) (hg : Monotone g) :
    let l := measure P hp
    l.V f + l.V g ≤ l.V (fun S => f S + g S) := by
  let l := measure P hp
  let F := fun S => f S - f ∅
  let G := fun S => g S - g ∅
  have fn : 0 ≤ F := fun S => sub_nonneg.mpr (hf (empty_subset S))
  have gn : 0 ≤ G := fun S => sub_nonneg.mpr (hg (empty_subset S))
  have fm : Monotone F := fun _ _ h => sub_le_sub (hf h) le_rfl
  have gm : Monotone G := fun _ _ h => sub_le_sub (hg h) le_rfl
  have e : l.E F * l.E G ≤ l.E (fun S => F S * G S) := by
    have u := fkg (μ:=l.p) (f:=F) (g:=G) (show 0 ≤ l.p from l.nonneg) fn gn fm gm (positive_association hp)
    rw [l.total,one_mul] at u
    exact u
  have k : l.V F + l.V G ≤ l.V (fun S => F S + G S) := by
    rw [l.Vadd]
    linarith only [e]
  have s : (fun S => F S + G S) = fun S => (f S + g S) - (f ∅ + g ∅) := by
    funext S
    unfold F G
    ring
  rw [s,l.Vshift] at k
  simpa only [F,G,l.Vshift] using k

#print axioms increasing
end Risk.Balance
