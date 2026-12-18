module
public import Shapley.Bonus.Shares
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Bonus.Three

/-!
# Exact three-player illustration

Player numbers and ranks are reduced by one in the code.
The six columns correspond in order to 123, 132, 213, 231, 312, 321.
Each column is an actual order. The enumeration is bijective.
-/

abbrev Player := Fin 3
abbrev Index := Fin 6

def ranks : Index → Player → Player :=
  ![![0,1,2],![0,2,1],![1,0,2],![2,0,1],![1,2,0],![2,1,0]]

lemma valid (k : Index) : Function.Bijective (ranks k) := by
  have e : ∀ k : Index, ∀ i j : Player, ranks k i = ranks k j → i = j := by decide
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j => e k i j,rfl⟩

def order (k : Index) : Order Player :=
  (Equiv.ofBijective _ (valid k)).trans (finCongr (Fintype.card_fin 3).symm)

lemma count : Fintype.card (Order Player) = 6 := by
  rw [Fintype.card_equiv (Fintype.equivFin Player),Fintype.card_fin]
  rfl

lemma complete : Function.Bijective order := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [count,Fintype.card_fin]⟩
  have a : ∀ k l : Index, (∀ i, ranks k i = ranks l i) → k = l := by decide
  intro k l e
  apply a k l
  intro i
  exact (finCongr (Fintype.card_fin 3).symm).injective (DFunLike.congr_fun e i)

def firstPair : Team Player := ⟨{0,1},by simp⟩
def secondPair : Team Player := ⟨{1,2},by simp⟩
def all : Team Player := ⟨univ,univ_nonempty⟩

def plan : Plan Player := Pi.single firstPair 1 + Pi.single secondPair 2 + Pi.single all 3

def a : Index → Player := ![1,1,0,0,1,0]
def b : Index → Player := ![2,1,2,2,1,1]
def c : Index → Player := ![2,1,2,0,1,0]

lemma winner (k : Index) (T : Team Player) (j : Player) (m : j ∈ T.val)
    (greatest : ∀ i ∈ T.val, ranks k i ≤ ranks k j) :
    (last (order k) T).val = j := by
  apply (order k).injective
  apply le_antisymm
  · exact greatest _ (last (order k) T).property
  exact last_le (order k) T ⟨j,m⟩

lemma outcomes (k : Index) :
    (last (order k) firstPair).val = a k ∧ (last (order k) secondPair).val = b k ∧
      (last (order k) all).val = c k := by
  have e : ∀ k : Index,
      (a k ∈ firstPair.val ∧ ∀ i ∈ firstPair.val, ranks k i ≤ ranks k (a k)) ∧
      (b k ∈ secondPair.val ∧ ∀ i ∈ secondPair.val, ranks k i ≤ ranks k (b k)) ∧
      (c k ∈ all.val ∧ ∀ i ∈ all.val, ranks k i ≤ ranks k (c k)) := by decide
  obtain ⟨⟨ma,ha⟩,⟨mb,hb⟩,mc,hc⟩ := e k
  exact ⟨winner k _ _ ma ha,winner k _ _ mb hb,winner k _ _ mc hc⟩

def payouts : Index → Pay Player :=
  ![![0,1,5],![0,6,0],![1,0,5],![4,0,2],![0,6,0],![4,2,0]]

theorem table (k : Index) : marginal plan (order k) = payouts k := by
  obtain ⟨ha,hb,hc⟩ := outcomes k
  rw [marginal_eq,plan,award_add,award_add,award_single,award_single,award_single,ha,hb,hc]
  funext i
  simp only [Pi.add_apply,Pi.single_apply]
  fin_cases k <;> fin_cases i <;> norm_num [a,b,c,payouts]

lemma average (f : Pay Player → ℝ) :
    (𝔼 π : Order Player, f (marginal plan π)) = (∑ k : Index, f (payouts k)) / 6 := by
  rw [Fintype.expect_eq_sum_div_card,count,Nat.cast_ofNat]
  congr 1
  symm
  exact Fintype.sum_equiv (Equiv.ofBijective order complete) _ _
    (fun k => congrArg f (table k).symm)

theorem mean : Shares.shapley plan = ![(3:ℝ)/2,5/2,2] := by
  funext i
  rw [←Shares.marginal_mean,average (fun x => x i)]
  fin_cases i <;> norm_num [Fin.sum_univ_succ,payouts]

theorem jackpot :
    (𝔼 π : Order Player, if marginal plan π 1 = 6 then (1:ℝ) else 0) = 1/3 := by
  rw [average (fun x => if x 1 = 6 then 1 else 0)]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [payouts]

theorem extra (k : Index) :
    marginal (plan + Pi.single firstPair 10) (order k) =
      payouts k + Pi.single (if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0) 10 := by
  have e : ∀ k : Index, a k = if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0 := by decide
  rw [marginal_eq,award_add,award_single,(outcomes k).1,←marginal_eq,table,e]

#print axioms complete
#print axioms table
#print axioms mean
#print axioms jackpot
#print axioms extra
end Bonus.Three
