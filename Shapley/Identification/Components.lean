module
public import Shapley.Identification.Groups
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
open Set
open scoped Classical
noncomputable section
namespace Identification
variable {P : Type} {v w : Game P}

/-!
# The full observation class

Take active coalitions, identify each coalition with its complement
and join any two nested sets. The quotient is the set of components
of the compatibility graph on active splits. The two orientations
of each component are independent, including when the graph is empty.
-/

abbrev Vertex (v : Game P) := {A : Set P // d v A ≠ 0}

def edge (v : Game P) (A B : Vertex v) : Prop :=
  A.val ⊆ B.val ∨ A.val = B.valᶜ

abbrev Component (v : Game P) := Quot (edge v)
abbrev Color (v : Game P) := Component v → Bool
abbrev Fiber (v : Game P) := {w : Game P // w ∅ = 0 ∧ SameLaw v w}

lemma dc (v : Game P) (A : Set P) : d v Aᶜ = d v A := by
  simp only [d,compl_compl,add_comm (v Aᶜ)]

def flipAt (c : Color v) (A : Set P) : Bool :=
  if h : d v A ≠ 0 then c (Quot.mk _ ⟨A,h⟩) else false

def twist (c : Color v) : Game P := fun A => if flipAt c A then dual v A else v A

lemma choice_active (c : Color v) (A : Vertex v) : flipAt c A.val = c (Quot.mk _ A) := by
  simp [flipAt,A.property]

lemma choice_compl (c : Color v) (A : Set P) : flipAt c Aᶜ = flipAt c A := by
  by_cases h : d v A = 0
  · simp [flipAt,h,dc]
  let X : Vertex v := ⟨A,h⟩
  let Y : Vertex v := ⟨Aᶜ,by rw [dc]; exact h⟩
  have e : Quot.mk (edge v) Y = Quot.mk _ X := Quot.sound (Or.inr rfl)
  exact (choice_active c Y).trans ((congrArg c e).trans (choice_active c X).symm)

lemma twist_d (c : Color v) (A : Set P) (hv : v ∅ = 0) :
    d (twist c) A = if flipAt c A then -d v A else d v A := by
  simp only [d,twist,choice_compl,dual,compl_compl,compl_univ,hv,sub_zero,ite_self]
  cases flipAt c A <;> simp
  ring

lemma valid_twist (hv : v ∅ = 0) (c : Color v) :
    twist c ∅ = 0 ∧ DataAgree v (twist c) := by
  refine ⟨by simp [twist,dual,hv],by simp [twist,dual,hv],?_,?_⟩
  · intro A
    simp only [twist,dual,choice_compl,compl_compl]
    cases flipAt c A <;> simp
  · intro A B hab
    rw [twist_d c A hv,twist_d c B hv]
    by_cases h : d v A = 0
    · simp [h]
    by_cases k : d v B = 0
    · simp [k]
    have same : Quot.mk (edge v) ⟨A,h⟩ = Quot.mk (edge v) ⟨B,k⟩ := Quot.sound (Or.inl hab)
    simp only [flipAt,dite_eq_left h,dite_eq_left k,same]
    split <;> simp

lemma equal_d (h : DataAgree v w) (A : Set P) : v A = w A ↔ d v A = d w A := by
  unfold d
  constructor <;> intro e <;> linarith [h.diff A,h.total]

lemma square_d (h : DataAgree v w) (A : Set P) : d v A ^ 2 = d w A ^ 2 := by
  simpa only [pow_two] using h.prod A A (by rfl)

lemma cohere (h : DataAgree v w) (A B : Vertex v) (e : edge v A B) :
    (v A.val = w A.val) ↔ (v B.val = w B.val) := by
  rw [equal_d h,equal_d h]
  rcases e with e|e
  · have p := h.prod A.val B.val e
    constructor
    · intro hA
      rw [←hA] at p
      exact mul_left_cancel₀ A.property p
    · intro hB
      rw [←hB] at p
      exact mul_right_cancel₀ B.property p
  · rw [e,dc,dc]

def orient (h : DataAgree v w) : Color v :=
  Quot.lift (fun A : Vertex v => decide (v A.val ≠ w A.val)) (by
    intro A B e
    simp only [ne_eq,cohere h A B e])

lemma recover (h : DataAgree v w) : twist (orient h) = w := by
  funext A
  by_cases eq : v A = w A
  · by_cases active : d v A = 0
    · simp [twist,flipAt,active,eq]
    · have z : flipAt (orient h) A = false := by
        rw [show flipAt (orient h) A = _ from choice_active (orient h) ⟨A,active⟩]
        simp [orient,eq]
      simp [twist,z,eq]
  have diff := (not_congr (equal_d h A)).mp eq
  have neg := ((sq_eq_sq_iff_eq_or_eq_neg).mp (square_d h A)).resolve_left diff
  have active : d v A ≠ 0 := by intro e; apply diff; linarith
  have z : flipAt (orient h) A = true := by
    rw [show flipAt (orient h) A = _ from choice_active (orient h) ⟨A,active⟩]
    simp [orient,eq]
  simp only [twist,z,ite_true,dual]
  unfold d at neg
  linarith [h.total,h.diff A]

lemma twist_inj {v : Game P} : Function.Injective (twist (v:=v)) := by
  intro c b e
  funext q
  induction q using Quot.inductionOn with
  | _ A =>
    have ne : dual v A.val ≠ v A.val := by
      intro h
      apply A.property
      unfold dual at h
      unfold d
      linarith
    have h := congrFun e A.val
    simp only [twist,choice_active] at h
    cases hc : c (Quot.mk _ A) <;> cases hb : b (Quot.mk _ A) <;>
      simp [hc,hb,ne,Ne.symm ne] at h ⊢

def orientations [Nonempty P] (hv : v ∅ = 0) : Color v ≃ Fiber v where
  toFun c := ⟨twist c,(valid_twist hv c).1,(valid_twist hv c).2.sufficient⟩
  invFun w := orient ((classification hv w.property.1).mp w.property.2)
  left_inv _ := twist_inj (recover _)
  right_inv _ := Subtype.ext (recover _)

theorem ambiguity [Finite P] [Nonempty P] (hv : v ∅ = 0) :
    Nat.card (Fiber v) = 2 ^ Nat.card (Component v) := by
  have fc : Finite (Component v) := Finite.of_surjective (Quot.mk (edge v)) Quot.exists_rep
  rw [Nat.card_congr (orientations hv).symm,Nat.card_fun]
  simp

/-- A sign restriction alone is enough for uniqueness. Any game in
which no two complementary coalitions can demand more than the total
has this property. -/
theorem sign_unique [Nonempty P] (hv : v ∅ = 0) (hw : w ∅ = 0)
    (hl : SameLaw v w)
    (av : ∀ A, v A + v Aᶜ ≤ v univ) (aw : ∀ A, w A + w Aᶜ ≤ w univ) : v = w := by
  have h := (classification hv hw).mp hl
  funext A
  apply (equal_d h A).mpr
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (square_d h A) with e|e
  · exact e
  · unfold d at *
    linarith [av A,aw A]


section Stability
variable [Fintype P]
open Finset in
def HasCore (v : Game P) : Prop :=
  ∃ x : P → ℝ, ∑ i, x i = v Set.univ ∧
    ∀ A : Set P, v A ≤ ∑ i, if i ∈ A then x i else 0

lemma demand {v : Game P} (h : HasCore v) (A : Set P) :
    v A + v Aᶜ ≤ v univ := by
  obtain ⟨x,total,ok⟩ := h
  apply (add_le_add (ok A) (ok Aᶜ)).trans
  rw [←Finset.sum_add_distrib,←total]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by by_cases he : i ∈ A <;> simp [he])

/-- At most one game with the given data can admit a core allocation. -/
theorem core_unique [Nonempty P] (hv : v ∅ = 0) (hw : w ∅ = 0)
    (hl : SameLaw v w) (cv : HasCore v) (cw : HasCore w) : v = w :=
  sign_unique hv hw hl (demand cv) (demand cw)
end Stability

#print axioms core_unique
#print axioms ambiguity
#print axioms sign_unique
end Identification
