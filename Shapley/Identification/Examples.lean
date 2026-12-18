module
public import Shapley.Identification.Reversal
public import Shapley.Identification.Supports
public import Shapley.Uncertainty.Quotas
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
open Set
open scoped Classical BigOperators
noncomputable section
namespace Identification.Examples

/-!
# Three small counterexamples

The first two show the difference between complementary demands and
a core allocation. The last one separates the full ungrouped vector
law from identification up to duality.
-/

variable {P : Type} [Fintype P]

def together : Game P := fun A => if A = Set.univ then 1 else 0
def alone : Game P := fun A => if A = ∅ then 0 else 1

omit [Fintype P] in
lemma counterpart : dual (together (P:=P)) = alone := by
  funext A
  simp only [dual,together,alone,ite_true]
  by_cases h : A = ∅ <;> simp [h]

lemma feasible [Nonempty P] : HasCore (together (P:=P)) := by
  obtain ⟨i⟩ := ‹Nonempty P›
  refine ⟨fun j => if j = i then 1 else 0,by simp [together],?_⟩
  intro A
  by_cases h : A = univ
  · simp [h,together]
  rw [together,ite_eq_right h]
  apply Finset.sum_nonneg
  intro j _
  by_cases e : j = i <;> by_cases f : j ∈ A <;> simp_all

theorem two [Nontrivial P] (i : P) :
    together (∅ : Set P) = 0 ∧ alone (∅ : Set P) = 0 ∧
    SameLaw (together (P:=P)) alone ∧ HasCore (together (P:=P)) ∧
    ¬ HasCore (alone (P:=P)) := by
  refine ⟨by simp [together,Set.empty_ne_univ],by simp [alone],?_,feasible,?_⟩
  · rw [←counterpart]
    exact dual_law _
  intro h
  have e : ({i} : Set P)ᶜ ≠ ∅ := by simp
  have f := demand h {i}
  norm_num [alone,e] at f

def size (A : Set P) := A.toFinset.card

def majority : Game P := fun A => if 2 ≤ size A then 1 else 0

lemma sizes (h : Fintype.card P = 3) (A : Set P) :
    size A + size Aᶜ = 3 := by
  have f : size Aᶜ = A.toFinsetᶜ.card := by
    apply congrArg Finset.card
    ext i
    simp
  rw [f,size,Finset.card_add_card_compl,h]

lemma obstruction {v : Game P} (tot : v univ = 1)
    (large : ∀ i : P, v {i}ᶜ = 1) : ¬HasCore v := by
  rintro ⟨x,e,b⟩
  rw [tot] at e
  have nonpos (i : P) : x i ≤ 0 := by
    have a := b {i}ᶜ
    rw [large] at a
    have sum : (∑ j, if j ∈ ({i} : Set P)ᶜ then x j else 0) + x i = 1 := by
      calc
        _ = (∑ j, if j ∈ ({i} : Set P)ᶜ then x j else 0) +
            ∑ j, if j = i then x j else 0 := by simp
        _ = ∑ j, x j := by
          rw [←Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          by_cases m : j = i <;> simp [m]
        _ = 1 := e
    have bnd := sub_nonpos.mpr a
    rw [eq_sub_iff_add_eq'.mpr sum]
    simpa [Set.mem_compl_iff] using bnd
  have a := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => nonpos i)
  linarith

theorem three (h : Fintype.card P = 3) :
    majority (∅ : Set P) = 0 ∧ (∀ A : Set P, d majority A = 0) ∧
      ¬ HasCore (majority (P:=P)) := by
  have total : majority (univ : Set P) = 1 := by simp [majority,size,h]
  refine ⟨by simp [majority,size],?_,obstruction total ?_⟩
  · intro A
    have s := sizes h A
    rw [d,total,majority,majority]
    split_ifs <;> norm_num <;> omega
  intro i
  have a := sizes h {i}
  rw [show size ({i} : Set P) = 1 by simp [size]] at a
  have g : 2 ≤ size ({i} : Set P)ᶜ := by omega
  exact ite_eq_left g

open OrderRisk in
/-- For each population of at least three players, quotas one and two
have the same ungrouped joint law and are neither equal nor dual. -/
theorem quotas [DecidableEq P] (n : 3 ≤ Fintype.card P) (i : P) :
    ∃ v w : OrderRisk.Game P, v ∅ = 0 ∧ w ∅ = 0 ∧ v ≠ w ∧ Cube.dual v ≠ w ∧
      ∀ F : (P → ℝ) → ℝ,
        (𝔼 π : Order P, F (vector v π)) = 𝔼 π : Order P, F (vector w π) := by
  let a : Slot P := ⟨0,by omega⟩
  let b : Slot P := ⟨1,by omega⟩
  refine ⟨threshold a,threshold b,by simp [threshold],by simp [threshold],?_,?_,?_⟩
  · intro e
    have r := congrFun e {i}
    norm_num [threshold,a,b] at r
  · intro e
    have r := congrFun e (Finset.univ \ {i})
    have c : (Finset.univ \ {i}).card = Fintype.card P - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
        Finset.card_singleton]
    have g : 0 < Fintype.card P := by omega
    have f : 1 < Fintype.card P - 1 := by omega
    rw [Cube.dual,Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] at r
    norm_num [threshold,a,b,c,g,f] at r
  intro F
  exact (threshold_law a F).trans (threshold_law b F).symm

#print axioms two
#print axioms three
#print axioms quotas
end Identification.Examples
