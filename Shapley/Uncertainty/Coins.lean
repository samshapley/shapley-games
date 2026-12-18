module
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Risk.Coins

/-!
# Conditioning on the last independent bit

The parameter t is the arrival time of the focal player. Earlier
arrivals within s form a subset of independently selected elements,
each present with probability t. The induction allows signed payoffs.
-/

variable {P : Type}

def mean (s : Finset P) (f : Finset P → ℝ) (t : ℝ) : ℝ :=
  ∑ A ∈ s.powerset, t^A.card * (1-t)^(s.card-A.card) * f A

lemma empty (f : Finset P → ℝ) (t : ℝ) : mean ∅ f t = f ∅ := by simp [mean]

lemma continuous (s : Finset P) (f : Finset P → ℝ) : Continuous (mean s f) := by
  unfold mean
  exact continuous_finsetSum _ fun A _ =>
    ((continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)).mul continuous_const

lemma comparison (s : Finset P) {f g : Finset P → ℝ} (h : ∀ A, f A ≤ g A)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : mean s f t ≤ mean s g t := by
  exact sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (h A)
    (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (sub_nonneg.mpr ht.2) _))

variable [DecidableEq P]

lemma step {i : P} {s : Finset P} (hi : i ∉ s) (f : Finset P → ℝ) (t : ℝ) :
    mean (insert i s) f t =
      (1-t)*mean s f t + t*mean s (fun A => f (insert i A)) t := by
  unfold mean
  rw [sum_powerset_insert hi,mul_sum,mul_sum,card_insert_of_notMem hi]
  congr 1
  · apply sum_congr rfl
    intro A hA
    have h := card_le_card (mem_powerset.mp hA)
    rw [show s.card + 1 - A.card = s.card - A.card + 1 by omega,pow_succ]
    ring
  apply sum_congr rfl
  intro A hA
  rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hA) hi),
    Nat.add_sub_add_right,pow_succ]
  ring

lemma include_mono {f : Finset P → ℝ} (h : Monotone f) (i : P) :
    Monotone fun A => f (insert i A) :=
  fun _ _ sub => h (insert_subset_insert i sub)

lemma up {f : Finset P → ℝ} (hf : Monotone f) (s : Finset P) (i : P)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    mean s f t ≤ mean s (fun A => f (insert i A)) t :=
  comparison s (fun A => hf (subset_insert i A)) ht

theorem increasing (s : Finset P) {f : Finset P → ℝ} (hf : Monotone f) :
    MonotoneOn (mean s f) (Set.Icc (0:ℝ) 1) := by
  induction s using Finset.induction_on generalizing f with
  | empty => intro a _ b _ _; simp [empty]
  | @insert i s hi ih =>
    intro a ha b hb ab
    rw [step hi,step hi]
    let F := fun A => f (insert i A)
    calc
      _ ≤ (1-a)*mean s f b + a*mean s F b :=
        add_le_add (mul_le_mul_of_nonneg_left (ih hf ha hb ab) (sub_nonneg.mpr ha.2))
          (mul_le_mul_of_nonneg_left (ih (include_mono hf i) ha hb ab) ha.1)
      _ ≤ _ := by
        have h : mean s f b ≤ mean s F b := up hf s i hb
        change _ ≤ (1-b)*mean s f b + b*mean s F b
        linarith only [mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr h)]

theorem association (s : Finset P) {f g : Finset P → ℝ}
    (hf : Monotone f) (hg : Monotone g) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    mean s f t * mean s g t ≤ mean s (fun A => f A * g A) t := by
  induction s using Finset.induction_on generalizing f g with
  | empty => simp [empty]
  | @insert i s hi ih =>
    let F := fun A => f (insert i A)
    let G := fun A => g (insert i A)
    have p : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    have a : mean s f t ≤ mean s F t := up hf s i ht
    have b : mean s g t ≤ mean s G t := up hg s i ht
    have e := mul_nonneg (mul_nonneg ht.1 p)
      (mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b))
    rw [step hi,step hi,step hi]
    calc
      _ ≤ (1-t)*(mean s f t * mean s g t) + t*(mean s F t * mean s G t) := by
        dsimp only [F,G] at e ⊢
        linarith only [e]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (ih hf hg) p)
        (mul_le_mul_of_nonneg_left (ih (include_mono hf i) (include_mono hg i)) ht.1)

#print axioms increasing
#print axioms association
end Risk.Coins
