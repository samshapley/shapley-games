module
public import Shapley.Identification.Queries
public import Shapley.Identification.Moments
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section
open Set
open scoped Classical
noncomputable section
namespace Identification.Graph

/-!
# The graph of unordered active splits

Its vertices identify complementary sides. Distinct vertices are
adjacent exactly when they have disjoint representatives. The connected
components of this simple graph are canonically equivalent to the quotient
of active coalitions used by the reconstruction proof.
-/

variable {P : Type} {v w : Game P}

def tag (A : Vertex v) : Split v := Quot.mk _ A
def part (A : Vertex v) : Component v := Quot.mk _ A

def other (A : Vertex v) : Vertex v := ⟨A.valᶜ,by rw [dc]; exact A.property⟩

lemma tag_other (A : Vertex v) : tag (other A) = tag A := Quot.sound (show
    opposite v (other A) A from rfl)

def sides (s : Split v) : Set (Set P) :=
  Quot.lift (fun A : Vertex v => ({A.val,A.valᶜ} : Set (Set P)))
    (by
      intro A B e
      change A.val = B.valᶜ at e
      rw [e,compl_compl,Set.pair_comm]) s

lemma tag_eq (A B : Vertex v) :
    tag A = tag B ↔ A.val = B.val ∨ A.val = B.valᶜ := by
  constructor
  · intro h
    have e : A.val ∈ sides (tag A) := Or.inl rfl
    rw [h] at e
    exact e
  rintro (e|e)
  · exact congrArg tag (Subtype.ext e)
  exact Quot.sound e

def graph (v : Game P) : SimpleGraph (Split v) where
  Adj a b := a ≠ b ∧ ∃ A B : Vertex v, tag A = a ∧ tag B = b ∧ Disjoint A.val B.val
  symm := ⟨by
    rintro a b ⟨ne,A,B,h,k,d⟩
    exact ⟨ne.symm,B,A,k,h,d.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma nested {A B : Vertex v} (h : A.val ⊆ B.val) :
    (graph v).connectedComponentMk (tag A) = (graph v).connectedComponentMk (tag B) := by
  by_cases e : tag A = tag B
  · rw [e]
  have adj : (graph v).Adj (tag A) (tag B) :=
    ⟨e,A,other B,rfl,tag_other B,Set.disjoint_left.mpr fun _ ha hb => hb (h ha)⟩
  exact SimpleGraph.ConnectedComponent.sound adj.reachable

theorem adjacency {a b : Split v} : (graph v).Adj a b ↔
    a ≠ b ∧ ∃ A B : Vertex v, tag A = a ∧ tag B = b ∧ A.val ⊂ B.val := by
  constructor
  · rintro ⟨ne,A,B,rfl,rfl,h⟩
    have sub : A.val ⊆ (other B).val := fun _ hx hy => Set.disjoint_left.mp h hx hy
    refine ⟨ne,A,other B,rfl,tag_other B,sub,?_⟩
    intro back
    exact ne ((tag_eq A B).mpr (.inr (Subset.antisymm sub back)))
  rintro ⟨ne,A,B,rfl,rfl,h⟩
  exact ⟨ne,A,other B,rfl,tag_other B,
    Set.disjoint_left.mpr fun _ ha hb => hb (h.1 ha)⟩

def group (a : Split v) : Component v :=
  Quot.lift part (fun _ _ e => Quot.sound (Or.inr e)) a

lemma group_path {a b : Split v} (p : (graph v).Reachable a b) : group a = group b := by
  obtain ⟨path⟩ := p
  induction path with
  | nil => rfl
  | cons e _ ih =>
    apply Eq.trans _ ih
    obtain ⟨_,A,B,rfl,rfl,h⟩ := adjacency.mp e
    exact Quot.sound (Or.inl h.1)

def connected (A : Vertex v) := (graph v).connectedComponentMk (tag A)

def components (v : Game P) : Component v ≃ (graph v).ConnectedComponent where
  toFun := Quot.lift connected (by
    intro A B e
    rcases e with h|h
    · exact nested h
    · exact congrArg (graph v).connectedComponentMk ((tag_eq _ _).mpr (.inr h)))
  invFun := Quot.lift group (fun _ _ => group_path)
  left_inv := by
    intro c
    induction c using Quot.inductionOn with | _ A => rfl
  right_inv := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ a => induction a using Quot.inductionOn with | _ A => rfl

abbrev Choices (v : Game P) := (graph v).ConnectedComponent → Bool

def reverseOn (b : Choices v) : Game P := twist (fun q => b (components v q))

lemma sign (hv : v ∅ = 0) (b : Choices v) (A : Vertex v) :
    d (reverseOn b) A.val = if b (connected A) then -d v A.val else d v A.val := by
  rw [reverseOn,twist_d _ _ hv,choice_active]
  rfl

theorem class_iff [Nonempty P] (hv : v ∅ = 0) (hw : w ∅ = 0) :
    SameLaw v w ↔ ∃! b : Choices v, reverseOn b = w := by
  constructor
  · intro h
    let a := (classification hv hw).mp h
    let b : Choices v := fun c => orient a ((components v).symm c)
    have eq : reverseOn b = w := by
      simp only [reverseOn,b,Equiv.symm_apply_apply]
      exact recover a
    refine ⟨b,eq,?_⟩
    intro c hc
    have e := twist_inj (hc.trans eq.symm)
    funext q
    obtain ⟨i,rfl⟩ := (components v).surjective q
    exact congrFun e i
  rintro ⟨b,rfl,_⟩
  exact (valid_twist hv _).2.sufficient

theorem identification [Nonempty P] (hv : v ∅ = 0) (hw : w ∅ = 0) :
    (Events v w ↔ MeansVariances v w) ∧
      (MeansVariances v w ↔ ∃! b : Choices v, reverseOn b = w) := by
  refine ⟨statistical hv hw,?_⟩
  rw [←statistical hv hw,events_iff,class_iff hv hw]

theorem count [Finite P] [Nonempty P] (hv : v ∅ = 0) :
    Nat.card (Fiber v) = 2 ^ Nat.card (graph v).ConnectedComponent := by
  rw [ambiguity hv,Nat.card_congr (components v)]

#print axioms adjacency
#print axioms identification
#print axioms count
end Identification.Graph
