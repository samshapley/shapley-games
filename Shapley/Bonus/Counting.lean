module
public import Shapley.Bonus.Quotas
public import Mathlib.Data.Finset.Powerset

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Bonus.Counting

/-!
# The quota proof by descending ranks

For each k, count the teams of size k+1 won by a given player.
Once the higher ranks have received every team due to them, the count
forces the same conclusion at the next rank.
-/

variable {P : Type} [Fintype P] [DecidableEq P]

def layer (k : ℕ) : Plan P := fun T => if T.val.card = k+1 then 1 else 0

lemma worth_layer (k : ℕ) (S : Finset P) :
    worth (layer k) S = (S.card.choose (k+1) : ℝ) := by
  have h : worth (layer k) S = ∑ _ ∈ S.powersetCard (k+1), (1:ℝ) := by
    simp only [worth,layer,←ite_and]
    rw [←sum_filter]
    refine sum_bij (fun T _ => T.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
      (fun _ _ => rfl)
    · intro T ht
      exact mem_powersetCard.mpr (mem_filter.mp ht).2
    intro A hA
    obtain ⟨s,c⟩ := mem_powersetCard.mp hA
    have ne : A.Nonempty := card_pos.mp (by omega)
    exact ⟨⟨A,ne⟩,mem_filter.mpr ⟨mem_univ _,s,c⟩,rfl⟩
  rw [h,sum_const,card_powersetCard,nsmul_eq_mul,mul_one]

theorem formula (k : ℕ) :
    (layer k : Plan P) = ∑ j : Rank P, (j.val.choose k : ℝ) • quota j := by
  apply worth_inj
  funext S
  rw [worth_layer,worth_sum]
  simp only [worth_smul,worth_quota,mul_ite,mul_one,mul_zero]
  rw [nested_sum (fun m => (m.choose k:ℝ)) _ (card_le_univ S)]
  generalize S.card = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,←ih,Nat.choose_succ_succ]
    simp [add_comm]

def won (σ : Selector P) (i : P) (k : ℕ) : Finset (Team P) :=
  univ.filter fun T => T.val.card = k+1 ∧ (σ T).val = i

lemma award_count (σ : Selector P) (i : P) (k : ℕ) :
    award (layer k) σ i = ((won σ i k).card : ℝ) := by
  rw [won,←sum_boole]
  simp only [award,layer,Finset.sum_apply,Pi.single_apply]
  apply sum_congr rfl
  intro T _
  split_ifs <;> simp_all

def Ranked (π : Order P) (σ : Selector P) : Prop :=
  ∀ j i, award (quota j) σ i = if π i = j then 1 else 0

theorem count {π : Order P} {σ : Selector P} (h : Ranked π σ) (i : P) (k : ℕ) :
    (won σ i k).card = (π i).val.choose k := by
  apply Nat.cast_injective (R:=ℝ)
  rw [←award_count,formula,award_sum]
  unfold Ranked at h
  simp [award_smul,h]

lemma won_iff {T : Team P} {σ : Selector P} {i : P} {k : ℕ} :
    T ∈ won σ i k ↔ T.val.card = k+1 ∧ (σ T).val = i := by simp [won]

theorem descending {π : Order P} {σ : Selector P} (h : Ranked π σ) : last π = σ := by
  have g : Ranked π (last π) := vote_last π
  have aux (n : ℕ) (T : Team P)
      (size : Fintype.card P ≤ (π (last π T).val).val+n) : (last π T).val = (σ T).val := by
    induction n generalizing T with
    | zero => have := (π (last π T).val).isLt; omega
    | succ n ih =>
      let i := (last π T).val
      let k := T.val.card-1
      have exact_size : T.val.card = k+1 := (Nat.sub_add_cancel (card_pos.mpr T.property)).symm
      have sub : won σ i k ⊆ won (last π) i k := by
        intro U hu
        obtain ⟨c,owner⟩ := won_iff.mp hu
        refine won_iff.mpr ⟨c,?_⟩
        have low := last_le π U (σ U)
        rw [owner] at low
        rcases low.eq_or_lt with e|e
        · exact (π.injective e).symm
        have lt : (π i).val < (π (last π U).val).val := e
        change Fintype.card P ≤ (π i).val+(n+1) at size
        exact (ih U (by omega)).trans owner
      have eq := eq_of_subset_of_card_le sub (by rw [count h,count g])
      have mem : T ∈ won (last π) i k := won_iff.mpr ⟨exact_size,rfl⟩
      rw [←eq] at mem
      exact (won_iff.mp mem).2.symm
  funext T
  exact Subtype.ext (aux (Fintype.card P) T (by omega))

theorem order_of_votes {σ : Selector P} (h : Good σ) :
    ∃ π : Order P, Ranked π σ ∧ last π = σ := by
  obtain ⟨π,e⟩ := voting_order h
  exact ⟨π,e,descending e⟩

#print axioms formula
#print axioms count
#print axioms descending
#print axioms order_of_votes
end Bonus.Counting
