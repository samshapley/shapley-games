module
public import Shapley.Bonus.Geometry

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Bonus.Sharpness
variable {P : Type} [Fintype P] [DecidableEq P]

/-!
# A family of non-order selectors

Ranks are zero based here. Moving selected dividends from the highest
player to the second highest is invisible in every quota game except
one adjacent pair. In the pair-counting game it swaps the top two ranks.
-/

def region (x y : P) (D : Finset P) (T : Team P) :=
  x ∈ T.val ∧ y ∈ T.val ∧ T.val ⊆ insert x (insert y D)

def amount (x y : P) (D : Finset P) (v : Plan P) :=
  ∑ T, if region x y D T then v T else 0

lemma second_difference (x y : P) (D : Finset P) (ne : x ≠ y)
    (hx : x ∉ D) (hy : y ∉ D) (v : Plan P) :
    amount x y D v = worth v (insert x (insert y D)) -
      worth v (insert x D) - worth v (insert y D) + worth v D := by
  rw [amount,worth,worth,worth,worth,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro T _
  by_cases a : x ∈ T.val
  · have n : ¬ T.val ⊆ D := fun e => hx (e a)
    have m : ¬ T.val ⊆ insert y D := fun e => hx ((mem_insert.mp (e a)).resolve_left ne)
    by_cases b : y ∈ T.val
    · have l : ¬ T.val ⊆ insert x D :=
        fun e => hy ((mem_insert.mp (e b)).resolve_left ne.symm)
      simp [region,a,b,n,m,l]
    · rw [ite_eq_right (show ¬region x y D T from fun e => b e.2.1)]
      rw [insert_comm,if_congr (subset_insert_iff_of_notMem b) rfl rfl]
      simp [n,m]
  · simp [region,a,subset_insert_iff_of_notMem a]

variable (h : 8 ≤ Fintype.card P)

def high : Rank P := ⟨Fintype.card P-1, by omega⟩
def second : Rank P := ⟨Fintype.card P-2, by omega⟩

def x (π : Order P) := π.symm (high h)
def y (π : Order P) := π.symm (second h)
def base (π : Order P) (j : Slot P) := prior π (π.symm (index j false))

omit [DecidableEq P] in
lemma distinct (π : Order P) : x h π ≠ y h π := by
  apply π.symm.injective.ne
  intro eq
  have a := congrArg Fin.val eq
  simp only [high,second] at a
  omega

omit [DecidableEq P] in
lemma base_size (π : Order P) (j : Slot P) : (base π j).card = 2*j.val := by
  simp [base,prior_card,index]

omit [DecidableEq P] in
lemma outside (π : Order P) (j : Slot P) : x h π ∉ base π j ∧ y h π ∉ base π j := by
  have := j.isLt
  simp [x,y,base,prior,index,high,second,Fin.lt_def]
  omega

omit [DecidableEq P] in
lemma highest (π : Order P) (T : Team P) (a : x h π ∈ T.val) :
    (last π T).val = x h π := by
  have le := last_le π T ⟨_,a⟩
  apply π.injective
  exact le_antisymm (by
    rw [x,Equiv.apply_symm_apply]
    have := (π (last π T).val).isLt
    simp only [Fin.le_def,high]
    omega) le

def shift (π : Order P) (j : Slot P) : Selector P := fun T =>
  if e : region (x h π) (y h π) (base π j) T then ⟨y h π,e.2.1⟩ else last π T

lemma payment (π : Order P) (j : Slot P) (v : Plan P) (i : P) :
    award v (shift h π j) i = award v (last π) i +
      (if i = y h π then amount (x h π) (y h π) (base π j) v else 0) -
      (if i = x h π then amount (x h π) (y h π) (base π j) v else 0) := by
  have add (p : Prop) [Decidable p] :
      (if p then amount (x h π) (y h π) (base π j) v else 0) =
        ∑ T : Team P, if p then (if region (x h π) (y h π) (base π j) T then v T else 0)
          else 0 := by by_cases e : p <;> simp [amount,e]
  rw [add,add]
  simp only [award,Finset.sum_apply,Pi.single_apply,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  by_cases e : region (x h π) (y h π) (base π j) T
  · simp [shift,e,highest h π T e.1]
  · simp [shift,e]

lemma amount_vote (π : Order P) (j : Slot P) (k : Rank P) :
    amount (x h π) (y h π) (base π j) (quota k) =
      if k = index j true then 1 else if k = index j false then -1 else 0 := by
  obtain ⟨hx,hy⟩ := outside h π j
  have hn : x h π ∉ insert (y h π) (base π j) := by simp [distinct h π,hx]
  rw [second_difference _ _ _ (distinct h π) hx hy]
  simp only [worth_quota,card_insert_of_notMem hn,card_insert_of_notMem hx,
    card_insert_of_notMem hy,base_size,Fin.ext_iff,index]
  split_ifs <;> norm_num <;> omega

/-- Each shifted selector violates voting at the upper quota of its pair. -/
lemma bad (π : Order P) (j : Slot P) : ¬ Good (shift h π j) := by
  intro g
  have hj := j.isLt
  have ne : π (x h π) ≠ index j true := by
    simp only [x,Equiv.apply_symm_apply,high,index]
    simp
    omega
  have p := g (index j true) (x h π)
  rw [payment,vote_last,amount_vote] at p
  norm_num [ne,distinct h π] at p

/-- Activation suppresses every modification that could change a quota. -/
lemma harmless {t : Ticket P} {k : Rank P} (a : active (quota k) t) (π : Order P) :
    award (quota k) (shift h π t.1) = award (quota k) (last π) := by
  have ne (b : Bool) : k ≠ index t.1 b := by
    intro e
    have g := lt_of_lt_of_le a (depth_le (quota k) t.1 b)
    rw [e,dist_refl] at g
    omega
  funext i
  rw [payment,amount_vote]
  simp [ne]

lemma amount_pairs (π : Order P) (j : Slot P) :
    amount (x h π) (y h π) (base π j) pairs = 1 := by
  obtain ⟨hx,hy⟩ := outside h π j
  have hn : x h π ∉ insert (y h π) (base π j) := by simp [distinct h π,hx]
  rw [second_difference _ _ _ (distinct h π) hx hy]
  simp only [worth_pairs,card_insert_of_notMem hn,card_insert_of_notMem hx,
    card_insert_of_notMem hy,base_size]
  generalize 2*j.val = m
  rw [Nat.choose_succ_succ (m+1) 1,Nat.choose_succ_succ m 1]
  simp [Nat.choose_one_right]

def flipRanks : Equiv.Perm (Order P) :=
  (Equiv.refl P).equivCongr (Equiv.swap (high h) (second h))

lemma exchange (π : Order P) (j : Slot P) :
    award pairs (shift h π j) = award pairs (last (flipRanks h π)) := by
  funext i
  rw [payment,amount_pairs,ranks,ranks]
  change _ = ((Equiv.swap (high h) (second h) (π i)).val : ℝ)
  have e : (high h).val = (second h).val + 1 := by simp only [high,second]; omega
  by_cases a : i = x h π
  · subst i
    rw [ite_eq_right (distinct h π),ite_eq_left rfl]
    simp only [x,Equiv.apply_symm_apply,Equiv.swap_apply_left,e,Nat.cast_add,Nat.cast_one]
    ring
  by_cases b : i = y h π
  · subst i
    rw [ite_eq_left rfl,ite_eq_right a]
    simp only [y,Equiv.apply_symm_apply,Equiv.swap_apply_right,e,Nat.cast_add,Nat.cast_one]
    ring
  · rw [ite_eq_right b,ite_eq_right a,Equiv.swap_apply_of_ne_of_ne]
    · ring
    · exact fun e' => a (π.eq_symm_apply.mpr e')
    · exact fun e' => b (π.eq_symm_apply.mpr e')

#print axioms bad
#print axioms harmless
#print axioms exchange
end Bonus.Sharpness
