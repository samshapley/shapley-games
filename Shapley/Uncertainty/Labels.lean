module
public import Shapley.Uncertainty.Permutations
public import Mathlib.Data.Fin.SuccPred

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section
namespace OrderRisk.Labels

/-!
# Arbitrarily named players

Transfer both the inequality and optimality to a given finite player
type and any given focal player. Relabeling preserves the entire list
of marginal contributions, after a bijection of arrival orders.
-/

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

def pull (e : P ≃ Q) (v : Game Q) : Game P := fun A => v (A.map e.toEmbedding)

def orders (e : P ≃ Q) : Order P ≃ Order Q :=
  e.equivCongr (finCongr (Fintype.card_congr e))

omit [DecidableEq P] [DecidableEq Q] in
lemma prior (e : P ≃ Q) (i : P) (π : Order P) :
    (before i π).map e.toEmbedding = before (e i) (orders e π) := by
  ext j
  obtain ⟨x,rfl⟩ := e.surjective j
  rw [mem_map_equiv,e.symm_apply_apply]
  simp only [before,mem_filter,mem_univ,true_and,orders,Equiv.equivCongr_apply_apply,
    Equiv.symm_apply_apply,Fin.lt_def,finCongr_apply_coe]

lemma marginal_eq (e : P ≃ Q) (v : Game Q) (i : P) (π : Order P) :
    marginal (pull e v) i π = marginal v (e i) (orders e π) := by
  simp only [marginal,pull,map_insert,prior,Equiv.toEmbedding_apply]

theorem variance_eq (e : P ≃ Q) (v : Game Q) (i : P) :
    uncertainty (pull e v) i = uncertainty v (e i) := by
  have m : (𝔼 π, marginal (pull e v) i π) = 𝔼 π, marginal v (e i) π :=
    Fintype.expect_equiv (orders e) _ _ (marginal_eq e v i)
  unfold uncertainty variance
  rw [m]
  apply Fintype.expect_equiv (orders e)
  intro π
  rw [marginal_eq]

omit [Fintype P] [Fintype Q] in
lemma preserves (e : P ≃ Q) {v : Game Q} (h : superadditive v) : superadditive (pull e v) := by
  refine ⟨by simp [pull,h.1],?_⟩
  intro A B d
  simp only [pull,map_union]
  exact h.2 _ _ ((disjoint_map _).mpr d)

def Bound (i : P) (C : ℝ) : Prop :=
  ∀ v w : Game P, superadditive v → superadditive w →
    C * (uncertainty v i + uncertainty w i) ≤ uncertainty (v+w) i

theorem transfer (e : P ≃ Q) (i : P) {C : ℝ} (h : Bound i C) : Bound (e i) C := by
  intro v w hv hw
  have a := h (pull e v) (pull e w) (preserves e hv) (preserves e hw)
  rw [show pull e v + pull e w = pull e (v+w) from rfl,variance_eq,variance_eq,variance_eq] at a
  exact a

theorem bound_iff (e : P ≃ Q) (i : P) (C : ℝ) : Bound i C ↔ Bound (e i) C :=
  ⟨transfer e i,fun h => by simpa only [Equiv.symm_apply_apply] using transfer e.symm _ h⟩

abbrev Others (i : P) := {j : P // j ≠ i}

lemma population (i : P) : Fintype.card (Others i) + 1 = Fintype.card P := by
  simpa only [Fintype.card_option] using Fintype.card_congr (Equiv.optionSubtypeNe i)

open Risk.Balance in
/-- Exact best coefficient at every player on every finite population
of size at least two. -/
theorem sharp (i : P) (n : 2 ≤ Fintype.card P) :
    IsGreatest {C | Bound i C} (coefficient (Fintype.card P - 1)) := by
  have pop := population i
  have e : Fintype.card P - 1 = Fintype.card (Others i) := by omega
  have b : {C | Bound i C} = {C | Risk.Balance.Bound (Others i) C} := by
    ext C
    exact (bound_iff (Equiv.optionSubtypeNe i) none C).symm
  rw [e,b]
  exact sharp_orders (by omega)

def Convex (v : Game P) : Prop := ∀ A B, v A + v B ≤ v (A ∩ B) + v (A ∪ B)

omit [Fintype P] [Fintype Q] in
lemma pull_convex (e : P ≃ Q) {v : Game Q} (hv : Convex v) : Convex (pull e v) := by
  intro A B
  simp only [pull,map_union,map_inter]
  exact hv _ _

theorem convex (i : P) (n : 2 ≤ Fintype.card P) {v w : Game P} (hv : Convex v) (hw : Convex w) :
    uncertainty v i + uncertainty w i ≤ uncertainty (v+w) i := by
  let e := Equiv.optionSubtypeNe i
  have hp : 0 < Fintype.card (Others i) := by have := population i; omega
  have h := Risk.Balance.convex_orders hp (v := pull e v) (w := pull e w)
    (pull_convex e hv) (pull_convex e hw)
  rw [show pull e v + pull e w = pull e (v+w) from rfl,variance_eq,variance_eq,variance_eq] at h
  exact h

#print axioms variance_eq
#print axioms sharp
#print axioms convex
end OrderRisk.Labels
