module
public import Shapley.Bonus.Selector
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum

@[expose] public section
open MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section
namespace Bonus
variable {P : Type} [Fintype P] [DecidableEq P]

/-!
# Quotas identify orders

Plans are coordinates for all normalized games. Quotas use zero-based
ranks, so q(k) first pays one at coalition size k+1.
-/

section Coordinates
variable {R : Type} [AddCommGroup R]

def worth (v : Team P → R) (S : Finset P) : R :=
  ∑ T : Team P, if T.val ⊆ S then v T else 0

lemma worth_zero (v : Team P → R) : worth v ∅ = 0 := by
  apply sum_eq_zero
  intro T _
  simp [T.property.ne_empty]

lemma worth_add (v w : Team P → R) (S : Finset P) :
    worth (v+w) S = worth v S + worth w S := by
  unfold worth
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro T _
  simp [ite_add_ite]

lemma worth_single (T : Team P) (d : R) (S : Finset P) :
    worth (Pi.single T d) S = if T.val ⊆ S then d else 0 := by
  unfold worth
  rw [sum_eq_single T]
  · simp
  · intro U _ e
    simp [Pi.single_eq_of_ne e]
  · simp

/-- Solve the dividend equations in order of increasing coalition size. -/
lemma solve (f : Finset P → R) (s : Finset (Team P)) :
    ∃ v : Team P → R, ∀ T ∈ s, worth v T.val = f T.val := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨T,ht,hmax⟩ := exists_max_image s (fun U => U.val.card) hs
      obtain ⟨v,hv⟩ := ih (s.erase T) (erase_ssubset ht)
      refine ⟨v+Pi.single T (f T.val - worth v T.val),?_⟩
      intro U hu
      rw [worth_add,worth_single]
      by_cases e : U = T
      · subst U
        simp
      · have h : ¬ T.val ⊆ U.val := fun he => e
          (Subtype.ext (eq_of_subset_of_card_le he (hmax U hu)).symm)
        simp [h,hv U (mem_erase.mpr ⟨e,hu⟩)]
    · exact ⟨0,fun T ht => (hs ⟨T,ht⟩).elim⟩

lemma exists_plan (f : Finset P → R) (h0 : f ∅ = 0) : ∃ v, worth v = f := by
  obtain ⟨v,hv⟩ := solve f univ
  refine ⟨v,?_⟩
  funext S
  rcases eq_empty_or_nonempty S with e|h
  · rw [e,worth_zero,h0]
  · exact hv ⟨S,h⟩ (mem_univ _)

lemma worth_inj : Function.Injective (worth (P:=P) (R:=R)) := by
  intro v w h
  by_contra e
  let s := univ.filter (fun T => v T ≠ w T)
  have hs : s.Nonempty := by
    by_contra hem
    exact e (funext fun T => by_contra fun h => hem ⟨T,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  obtain ⟨T,ht,hmin⟩ := exists_min_image s (fun U => U.val.card) hs
  have sum : ∑ U : Team P, ((if U.val ⊆ T.val then v U else 0) -
      (if U.val ⊆ T.val then w U else 0)) = 0 := by
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun h T.val)
  rw [sum_eq_single T] at sum
  · apply (mem_filter.mp ht).2
    simpa [sub_eq_zero] using sum
  · intro U _ hu
    by_cases he : U.val ⊆ T.val
    · have eq : v U = w U := by
        by_contra ne
        exact hu (Subtype.ext (eq_of_subset_of_card_le he
          (hmin U (mem_filter.mpr ⟨mem_univ _,ne⟩))))
      simp [eq]
    · simp [he]
  · simp

lemma worth_sum {I : Type} [Fintype I] (v : I → Team P → R) (S : Finset P) :
    worth (∑ k, v k) S = ∑ k, worth (v k) S := by
  unfold worth
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (k : I) T => if T.val ⊆ S then v k T else 0)]
  apply sum_congr rfl
  intro T _
  by_cases he : T.val ⊆ S <;> simp [Finset.sum_apply,he]

end Coordinates


abbrev Rank (P : Type) [Fintype P] := Fin (Fintype.card P)
abbrev Order (P : Type) [Fintype P] := P ≃ Rank P

def vote (k : Rank P) (S : Finset P) : ℤ := if k.val < S.card then 1 else 0

def coeff (k : Rank P) : Team P → ℤ :=
  (exists_plan (vote k) (by simp [vote])).choose

def quota (k : Rank P) : Plan P := fun T => coeff k T

lemma worth_quota (k : Rank P) (S : Finset P) :
    worth (quota k) S = if k.val < S.card then 1 else 0 := by
  have h : worth (coeff k) = vote k := (exists_plan (vote k) (by simp [vote])).choose_spec
  have e := congrArg (fun y : ℤ => (y:ℝ)) (congrFun h S)
  simpa [worth,quota,vote,apply_ite] using e

lemma quota_integral (k : Rank P) (σ : Selector P) (i : P) :
    ∃ z : ℤ, (z : ℝ) = award (quota k) σ i := by
  refine ⟨∑ T, if i = (σ T).val then coeff k T else 0,?_⟩
  simp [award,quota,Finset.sum_apply,Pi.single_apply,apply_ite]

lemma efficient (v : Plan P) (σ : Selector P) : ∑ i, award v σ i = worth v univ := by
  simp only [award,worth,Finset.sum_apply]
  rw [sum_comm]
  simp [Pi.single_apply]

lemma award_sum {I : Type} [Fintype I] (a : I → Plan P) (σ : Selector P) (i : P) :
    award (∑ k, a k) σ i = ∑ k, award (a k) σ i := by
  simp only [award,Finset.sum_apply, Pi.single_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp [Finset.sum_ite_irrel]

def Good (σ : Selector P) : Prop := ∀ k i, 0 ≤ award (quota k) σ i

/-- Nonnegativity and integrality imply one whole vote for one player. -/
lemma winner {σ : Selector P} (h : Good σ) (k : Rank P) :
    ∃ i, award (quota k) σ = Pi.single i 1 := by
  let a := award (quota k) σ
  have hn : ∀ j ∈ univ, 0 ≤ a j := fun j _ => h k j
  have sum : ∑ i, a i = 1 := by simp [a, efficient, worth_quota, k.isLt]
  have pos : ∃ i, a i ≠ 0 := by
    by_contra! zero
    simp [zero] at sum
  obtain ⟨i,hi⟩ := pos
  obtain ⟨z,hz⟩ : ∃ z : ℤ, (z : ℝ) = a i := quota_integral k σ i
  have zp : (0 : ℝ) < z := by rw [hz]; exact lt_of_le_of_ne (hn i (mem_univ _)) hi.symm
  have h1 : 1 ≤ z := Int.add_one_le_of_lt (by exact_mod_cast zp : 0 < z)
  have eq : a i = 1 := le_antisymm ((single_le_sum hn (mem_univ i)).trans_eq sum)
    (by rw [←hz]; exact_mod_cast h1)
  have rem : ∑ j ∈ univ.erase i, a j = 0 := by
    have e := sum_erase_add univ a (mem_univ i)
    linarith
  refine ⟨i,?_⟩
  funext j
  by_cases e : j = i
  · subst j; rw [Pi.single_eq_same]; exact eq
  · rw [Pi.single_eq_of_ne e]
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => h k j)).mp rem j
      (mem_erase.mpr ⟨e,mem_univ _⟩)


lemma nested_sum {n : ℕ} (f : ℕ → ℝ) (m : ℕ) (hm : m ≤ n) :
    (∑ k : Fin n, if k.val < m then f k.val else 0) = ∑ k ∈ range m, f k := by
  rw [←sum_filter]
  refine sum_bij (fun i _ => i.val) (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
    (fun _ _ _ _ e => Fin.ext e) ?_ (fun _ _ => rfl)
  intro i hi
  have h := mem_range.mp hi
  exact ⟨⟨i,h.trans_le hm⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

/-- Each player must collect one vote over the whole list of quotas. -/
lemma all_votes (σ : Selector P) (i : P) : ∑ k, award (quota k) σ i = 1 := by
  let t : P → Team P := fun j => ⟨{j},singleton_nonempty j⟩
  have e : (∑ k : Rank P, quota k) = ∑ j, (Pi.single (t j) 1 : Plan P) := by
    apply worth_inj
    funext S
    rw [worth_sum,worth_sum]
    simp only [worth_quota,worth_single,t,singleton_subset_iff]
    rw [nested_sum (fun _ => 1) _ (card_le_univ S)]
    simp
  have h (j) : (σ (t j)).val = j := mem_singleton.mp (σ (t j)).property
  rw [←award_sum,e,award_sum]
  simp [award_single,h,Pi.single_apply]

lemma voting_order {σ : Selector P} (h : Good σ) :
    ∃ π : Order P, ∀ k i, award (quota k) σ i = if π i = k then 1 else 0 := by
  choose j hj using winner h
  have surj : Function.Surjective j := by
    intro i
    by_contra bad
    have e (k : Rank P) : i ≠ j k := fun a => bad ⟨k,a.symm⟩
    have z := all_votes σ i
    simp [hj,e] at z
  have bij : Function.Bijective j :=
    (Fintype.bijective_iff_surjective_and_card j).mpr ⟨surj,by simp [Rank]⟩
  let e := Equiv.ofBijective j bij
  refine ⟨e.symm,?_⟩
  intro k i
  simp only [hj,Pi.single_apply,Equiv.symm_apply_eq]
  rfl

/-- Pick the last member of each coalition in a given order. -/
def last (π : Order P) : Selector P := fun T =>
  ⟨(T.val.exists_max_image π T.property).choose,
   (T.val.exists_max_image π T.property).choose_spec.1⟩

omit [DecidableEq P] in
lemma last_le (π : Order P) (T : Team P) (i : ↥T.val) :
    π i.val ≤ π (last π T).val := (T.val.exists_max_image π T.property).choose_spec.2 i i.property

def prior (π : Order P) (i : P) := univ.filter (fun j => π j < π i)

omit [DecidableEq P] in
lemma prior_card (π : Order P) (i : P) : (prior π i).card = (π i).val := by
  have e : (prior π i).image π = Iio (π i) := by
    ext k
    simp [prior,←Equiv.eq_symm_apply]
  rw [←card_image_of_injective _ π.injective,e,Fin.card_Iio]

lemma award_marginal (v : Plan P) (π : Order P) (i : P) :
    award v (last π) i = worth v (insert i (prior π i)) - worth v (prior π i) := by
  simp only [award,Finset.sum_apply,Pi.single_apply,worth,←sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  have a : T.val ⊆ prior π i ↔ π (last π T).val < π i := by
    constructor
    · exact fun s => (mem_filter.mp (s (last π T).property)).2
    · exact fun e j hj => mem_filter.mpr ⟨mem_univ _,(last_le π T ⟨j,hj⟩).trans_lt e⟩
  have b : T.val ⊆ insert i (prior π i) ↔ π (last π T).val ≤ π i := by
    constructor
    · intro s
      rcases mem_insert.mp (s (last π T).property) with e|e
      · exact le_of_eq (congrArg π e)
      · exact le_of_lt (mem_filter.mp e).2
    · intro e j hj
      rcases lt_or_eq_of_le ((last_le π T ⟨j,hj⟩).trans e) with g|g
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,g⟩)
      · exact mem_insert.mpr (Or.inl (π.injective g))
  rw [if_congr a rfl rfl, if_congr b rfl rfl]
  by_cases e : i = (last π T).val
  · subst i; simp
  · have l : π (last π T).val ≤ π i ↔ π (last π T).val < π i :=
      ⟨fun z => lt_of_le_of_ne z (π.injective.ne (Ne.symm e)),le_of_lt⟩
    simp [e,l]

lemma vote_last (π : Order P) (k : Rank P) (i : P) :
    award (quota k) (last π) i = if π i = k then 1 else 0 := by
  have hi : i ∉ prior π i := by simp [prior]
  rw [award_marginal,worth_quota,worth_quota,card_insert_of_notMem hi,prior_card]
  rcases lt_trichotomy k (π i) with lt|eq|gt
  · simp [lt.ne',lt,lt.le]
  · subst k; simp
  · simp [gt.ne,gt.not_ge,gt.not_gt]


lemma worth_smul (a : ℝ) (v : Plan P) (S : Finset P) :
    worth (a • v) S = a * worth v S := by
  simp [worth,Finset.mul_sum]

lemma award_smul (a : ℝ) (v : Plan P) (σ : Selector P) (i : P) :
    award (a • v) σ i = a * award v σ i := by
  simp [award,Finset.sum_apply,Pi.single_apply,Finset.mul_sum]

lemma worth_ones (S : Finset P) : worth (1 : Plan P) S = 2^S.card - 1 := by
  have e : worth (1 : Plan P) S = ∑ _ ∈ S.powerset.erase ∅, (1 : ℝ) := by
    unfold worth
    rw [←sum_filter]
    refine sum_bij (fun T _ => T.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
      (fun _ _ => rfl)
    · intro T ht
      exact mem_erase.mpr ⟨T.property.ne_empty,mem_powerset.mpr (mem_filter.mp ht).2⟩
    · intro A ha
      obtain ⟨ne,hm⟩ := mem_erase.mp ha
      exact ⟨⟨A,nonempty_iff_ne_empty.mpr ne⟩,mem_filter.mpr
        ⟨mem_univ _,mem_powerset.mp hm⟩,rfl⟩
  rw [e,sum_const,nsmul_eq_mul,card_erase_of_mem (empty_mem_powerset _),
    Nat.cast_sub (card_pos.mpr ⟨∅,empty_mem_powerset S⟩)]
  simp

lemma ones :
    (1 : Plan P) = ∑ k : Rank P, ((2:ℝ)^k.val) • quota k := by
  apply worth_inj
  funext S
  rw [worth_ones,worth_sum]
  simp only [worth_smul,worth_quota,mul_ite,mul_one,mul_zero]
  rw [nested_sum (fun n => (2:ℝ)^n) _ (card_le_univ S)]
  generalize S.card = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,pow_succ,←ih]
    ring

/-- Aggregate all coalition choices against their recipients' ranks. -/
lemma score (π : Order P) (σ : Selector P) :
    (∑ i, ((π i).val : ℝ) * award 1 σ i) =
      ∑ T, ((π (σ T).val).val : ℝ) := by
  simp only [award,Finset.sum_apply,Finset.mul_sum]
  rw [sum_comm]
  simp [Pi.single_apply]

/-- Every nonnegative quota allocation comes from an order.

First infer an order from the quota winners. On the all-dividends-one
plan the actual selector then has the same rank-weighted score as the
order selector. The latter maximizes every summand separately, forcing
the two selectors to agree on every coalition. -/
theorem order_of_good {σ : Selector P} (h : Good σ) : ∃ π, last π = σ := by
  obtain ⟨π,hπ⟩ := voting_order h
  have e (i : P) : award 1 σ i = award 1 (last π) i := by
    rw [ones,award_sum,award_sum]
    simp only [award_smul,vote_last,hπ]
  have equal : (∑ T, ((π (σ T).val).val : ℝ)) =
      ∑ T, ((π (last π T).val).val : ℝ) := by
    rw [←score,←score]
    simp only [e]
  have le (T : Team P) (_ : T ∈ univ) :
      ((π (σ T).val).val : ℝ) ≤ ((π (last π T).val).val : ℝ) :=
    Nat.cast_le.mpr (last_le π T (σ T))
  refine ⟨π,?_⟩
  funext T
  exact Subtype.ext (π.injective (Fin.ext (Nat.cast_injective
    ((sum_eq_sum_iff_of_le le).mp equal T (mem_univ _)).symm)))

theorem good_iff (σ : Selector P) : Good σ ↔ ∃ π, last π = σ := by
  refine ⟨order_of_good,?_⟩
  rintro ⟨π,rfl⟩ k i
  rw [vote_last]
  split <;> simp

/-- By linearity in the quota games, the game counting pairs records
all ranks. -/
def pairs : Plan P := ∑ k : Rank P, (k.val : ℝ) • quota k

lemma worth_pairs (S : Finset P) : worth pairs S = (S.card.choose 2 : ℝ) := by
  unfold pairs
  rw [worth_sum]
  simp only [worth_smul,worth_quota,mul_ite,mul_one,mul_zero]
  rw [nested_sum (fun n => (n:ℝ)) _ (card_le_univ S)]
  generalize S.card = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ]
    simp [add_comm]

lemma ranks (π : Order P) (i : P) : award pairs (last π) i = (π i).val := by
  unfold pairs
  rw [award_sum]
  simp [award_smul,vote_last]

omit [DecidableEq P] in
lemma inj_last : Function.Injective (last (P:=P)) := by
  intro π τ e
  ext i
  exact Nat.cast_injective (R:=ℝ) (by rw [←ranks,←ranks,e])

#print axioms good_iff
#print axioms award_marginal
end Bonus
