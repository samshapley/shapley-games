module
public import Shapley.Bonus.Relabel
public import Mathlib.Tactic.Abel

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Bonus.Endpoints

/-!
# Moving some or all of the grand dividend

The independent-selector example moves the whole dividend.
The one-unit example only moves the excess over a cutoff.
-/

variable {P : Type} [Fintype P] (h : 2 ≤ Fintype.card P)

def grand : Team P := ⟨univ,card_pos.mp (by rw [card_univ]; omega)⟩

def firstRank : Rank P := ⟨0, by omega⟩

def first (π : Order P) : P := π.symm (firstRank h)

def finalPlayer (π : Order P) := (last π (grand h)).val

lemma first_zero (π : Order P) : (π (first h π)).val = 0 := by
  simp [first,firstRank]

lemma distinct (π : Order P) : first h π ≠ finalPlayer h π := by
  let i := π.symm (⟨1,by omega⟩ : Rank P)
  have pos : (π i).val = 1 := by simp [i]
  have le : (π i).val ≤ (π (finalPlayer h π)).val :=
    last_le π (grand h) ⟨i,mem_univ _⟩
  intro e
  rw [←e,first_zero,pos] at le
  omega

lemma labels (e : Equiv.Perm P) : Label.team e (grand h) = grand h := by
  apply Subtype.ext
  ext i
  rw [Label.team_val,mem_map_equiv]
  simp [grand]

lemma first_label (e : Equiv.Perm P) (π : Order P) :
    first h (Label.order e π) = e (first h π) := by
  apply (Label.order e π).injective
  rw [Label.order_apply]
  simp [first]

lemma last_label (e : Equiv.Perm P) (π : Order P) :
    finalPlayer h (Label.order e π) = e (finalPlayer h π) := by
  have eq := Label.last_apply e π (grand h)
  rw [labels] at eq
  exact eq

variable [DecidableEq P]

def move (π : Order P) (amount : ℝ) : Pay P :=
  Pi.single (first h π) amount - Pi.single (finalPlayer h π) amount

lemma move_zero (π : Order P) : move h π 0 = 0 := by simp [move]

lemma move_add (π : Order P) (a b : ℝ) :
    move h π (a+b) = move h π a + move h π b := by
  simp only [move,Pi.single_add]
  abel

lemma move_at (e : Equiv.Perm P) (π : Order P) (a : ℝ) (i : P) :
    move h (Label.order e π) a (e i) = move h π a i := by
  simp only [move,first_label,last_label,Pi.sub_apply,Pi.single_apply,e.injective.eq_iff]

def reroute (π : Order P) : Selector P :=
  Function.update (last π) (grand h) ⟨first h π,mem_univ _⟩

lemma adjusted (v : Plan P) (π : Order P) :
    award v (reroute h π) = award v (last π) + move h π (v (grand h)) := by
  let T := grand h
  let d : Plan P := Pi.single T (v T)
  have eq : award (v-d) (reroute h π) = award (v-d) (last π) := by
    unfold award
    apply sum_congr rfl
    intro U _
    by_cases e : U = T
    · subst U
      simp [d]
    · simp only [reroute,Function.update_of_ne (show U ≠ grand h from e)]
  rw [award_sub,award_sub] at eq
  have one : award d (reroute h π) = Pi.single (first h π) (v T) := by
    simp only [d,award_single,reroute,T,Function.update_self]
  have two : award d (last π) = Pi.single (finalPlayer h π) (v T) := award_single _ _ _
  rw [one,two] at eq
  rw [←sub_add_cancel (award v (reroute h π)) (Pi.single (first h π) (v T)),eq]
  dsimp only [move,T]
  abel

#print axioms adjusted
end Bonus.Endpoints
