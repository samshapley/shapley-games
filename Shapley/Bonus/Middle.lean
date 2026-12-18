module
public import Shapley.Bonus.EdgeMass

@[expose] public section
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace Bonus.Games

/-!
# Two generic games at the resolution limit of payment probabilities

Add the quota worth one exactly above the middle predecessor level.
Only middle-level increments change. We choose the base game so that
in each direction neither game has any ties. Therefore the loss or
gain in probability at any one amount is at most the mass of one
middle-level edge, even if moving amounts collide with each other.
-/

open Identification.Cube (Space genericSet inc)
variable {P : Type} [Fintype P] [DecidableEq P] {v w : Game P}

def AgreesOffMiddle (v w : Game P) : Prop :=
  ∀ (i : P) (A : Finset P), i ∉ A → A.card ≠ (Fintype.card P-1)/2 →
    inc v.val i A = inc w.val i A

lemma AgreesOffMiddle.reverse (a : AgreesOffMiddle v w) : AgreesOffMiddle w v :=
  fun i A h k => (a i A h k).symm

lemma gain (g : Generic v) (h : Generic w) (a : AgreesOffMiddle v w) (i : P) (z : ℝ) :
    observed v i z - observed w i z ≤ least (Fintype.card P) := by
  have p : 0 ≤ observed w i z := measureReal_nonneg
  have q := least_pos (Fintype.card P)
  rcases dichotomy v i z with ⟨⟨A,ha,rfl⟩,_⟩|⟨_,e⟩
  · rw [frequency g i A ha]
    by_cases e : A.card = (Fintype.card P-1)/2
    · rw [e,middle]
      exact sub_le_self _ p
    rw [a i A ha e,frequency h i A ha,sub_self]
    exact q.le
  linarith

def atMiddle (P : Type) [Fintype P] : Game P :=
  ⟨fun S => if (Fintype.card P-1)/2 < S.card then 1 else 0,by simp⟩

lemma threshold_change (v : Game P) : AgreesOffMiddle v (combine v (atMiddle P)) := by
  intro i A absent off
  simp only [inc,combine,Pi.add_apply,atMiddle,card_insert_of_notMem absent]
  have same : (Fintype.card P-1)/2 < A.card+1 ↔ (Fintype.card P-1)/2 < A.card := by omega
  simp only [same]
  ring

omit [DecidableEq P] in
lemma changes_total [Nonempty P] (v : Game P) :
    (combine v (atMiddle P)).val univ = v.val univ + 1 := by
  have p := Fintype.card_pos (α:=P)
  have h : (Fintype.card P-1)/2 < Fintype.card P := by omega
  simp [combine,atMiddle,h]

lemma different [Nonempty P] (v : Game P) : ¬ Same v (combine v (atMiddle P)) := by
  have t := changes_total v
  rintro (e|e)
  · rw [e] at t
    linarith
  rw [e,Identification.Cube.dual,sdiff_self,show v.val ⊥ = 0 from v.property] at t
  linarith

lemma both_generic (u : Game P) : ∃ v, Generic v ∧ Generic (combine v u) := by
  have ⟨op,dens⟩ := Identification.Cube.generic P
  let U := (fun x : Space P => x + space u) ⁻¹' genericSet P
  have uo : IsOpen U := op.preimage (continuous_id.add continuous_const)
  obtain ⟨y,hy⟩ := dens.nonempty
  have un : U.Nonempty := ⟨y-space u,by simpa [U]⟩
  obtain ⟨x,hx,h⟩ := dens.inter_open_nonempty U uo un
  exact ⟨⟨x.val,x.property⟩,h,hx⟩

theorem hard_pair (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] :
    ∃ v w : Game P, Generic v ∧ Generic w ∧ ¬ Same v w ∧
      (∀ i z, |observed v i z - observed w i z| ≤ least (Fintype.card P)) := by
  obtain ⟨v,g,h⟩ := both_generic (atMiddle P)
  refine ⟨v,combine v (atMiddle P),g,h,different v,?_⟩
  intro i z
  have a := threshold_change v
  have b := gain h g a.reverse i z
  exact abs_le.mpr ⟨by linarith,gain g h a i z⟩

#print axioms hard_pair
end Bonus.Games
