module
public import Shapley.Identification.Generic
public import Shapley.Uncertainty.Orders
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Identification.Cube

/-!
# What an ungrouped observer sees

Every predecessor set is realized by an order, so the edge support
is exactly the range of the ordinary marginal contribution random
variable. On the open dense set the two surviving games are distinct
whenever there are at least two players.
-/

variable {P : Type} [DecidableEq P] [Fintype P]

omit [DecidableEq P] in
lemma realizes {i : P} {A : Finset P} (hi : i ∉ A) :
    ∃ π : OrderRisk.Order P, OrderRisk.before i π = A := by
  have small : A.card < Fintype.card P := by
    have s : A ⊂ univ := ⟨subset_univ _,fun e => hi (e (mem_univ i))⟩
    simpa only [card_univ] using card_lt_card s
  let k : Fin (Fintype.card P) := ⟨A.card,small⟩
  let r := Fintype.equivFin P
  obtain ⟨p,e⟩ := Equiv.Perm.exists_map_finset_eq (A.map r.toEmbedding) (Iio k)
    (by rw [card_map,Fin.card_Iio])
  let t := r.trans p
  have earlier (j : P) : t j < k ↔ j ∈ A := by
    change p (r j) < k ↔ _
    rw [←mem_Iio,←e,mem_map_equiv,p.symm_apply_apply,mem_map_equiv,r.symm_apply_apply]
  have late : ¬ t i < k := fun h => hi ((earlier _).mp h)
  refine ⟨t.trans (Equiv.swap (t i) k),?_⟩
  ext j
  simp only [OrderRisk.before,mem_filter,mem_univ,true_and,Equiv.trans_apply,
    Equiv.swap_apply_left,←earlier]
  by_cases a : t j = t i
  · rw [a,Equiv.swap_apply_left]
    simp [late]
  by_cases b : t j = k
  · rw [b,Equiv.swap_apply_right]
    simp [late]
  rw [Equiv.swap_apply_of_ne_of_ne a b]

theorem range (v : Game P) (i : P) :
    support v i = Set.range (OrderRisk.marginal v i) := by
  ext x
  constructor
  · rintro ⟨A,h,rfl⟩
    obtain ⟨π,e⟩ := realizes h
    exact ⟨π,by rw [OrderRisk.marginal,e]; rfl⟩
  rintro ⟨π,rfl⟩
  exact ⟨OrderRisk.before i π,by simp [OrderRisk.before],rfl⟩

theorem distinct_dual [Nontrivial P] {v : Game P} (h : Separated v 0) :
    v ≠ dual v := by
  obtain ⟨i,j,ne⟩ := exists_pair_ne P
  have hi : i ∉ univ \ ({i} : Finset P) := by simp
  have diff : ∅ ≠ univ \ ({i} : Finset P) := by
    intro e
    have a : j ∈ univ \ ({i} : Finset P) := by simp [ne.symm]
    simp [←e] at a
  have a := h.distinct i ∅ _ (notMem_empty _) hi diff
  intro eq
  have e : insert i (univ \ ({i} : Finset P)) = univ := by ext; simp
  have same : inc v i ∅ = inc v i (univ \ {i}) := by
    have r := congrFun eq {i}
    have z := congrFun eq ∅
    simp only [dual,sdiff_empty] at r z
    unfold inc
    rw [e,insert_empty_eq]
    linarith
  simp [same] at a

theorem from_orders [Nontrivial P] {v : Space P} (h : v ∈ genericSet P) :
    v.val ≠ dual v.val ∧ ∀ w : Game P, w ∅ = 0 →
      ((∀ i, Set.range (OrderRisk.marginal v.val i) = Set.range (OrderRisk.marginal w i)) ↔
        w = v.val ∨ w = dual v.val) := by
  obtain ⟨_,pos,g⟩ := margin h
  refine ⟨distinct_dual (separated (g 0 pos.le) le_rfl),?_⟩
  intro w hw
  simp only [←range]
  exact generic_iff h hw

#print axioms range
#print axioms from_orders
end Identification.Cube
