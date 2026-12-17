module
public import Shapley.Identification.Components
public import Shapley.Identification.Milner
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Option

@[expose] public section
open scoped Classical
noncomputable section
namespace Identification.Extremal

/-!
# Sharp bound on the number of components

Label one distinguished player by none. Each split has a side avoiding
that player. Selecting a split from each component gives an intersecting
antichain. In the other direction an entire layer just above half size
gives the maximum possible number, even among strictly increasing games.
-/

abbrev Player (m : ℕ) := Option (Fin m)
variable {m : ℕ} {v : Game (Player m)}

def side (A : Set (Player m)) : Set (Player m) := if none ∈ A then Aᶜ else A

def face (A : Set (Player m)) := Finset.univ.filter fun i : Fin m => some i ∈ side A

lemma omit_none (A : Set (Player m)) : none ∉ side A := by
  by_cases h : none ∈ A <;> simp [side,h]

lemma face_compl (A : Set (Player m)) : face Aᶜ = face A := by
  by_cases h : none ∈ A <;> simp [face,side,h]

lemma face_sub {A B : Set (Player m)} (h : face A ⊆ face B) : side A ⊆ side B := by
  rintro (_|i) hi
  · exact (omit_none A hi).elim
  · exact (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))).2

lemma face_sep {A B : Set (Player m)} (h : Disjoint (face A) (face B)) : side A ⊆ (side B)ᶜ := by
  rintro (_|i) hi
  · exact (omit_none A hi).elim
  · intro hb
    exact Finset.disjoint_left.mp h
      (show i ∈ face A from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)

def switchSide (a : Vertex v) : Vertex v :=
  ⟨side a.val,by unfold side; split <;> simp [dc,a.property]⟩

def other (a : Vertex v) : Vertex v := ⟨a.valᶜ,by rw [dc]; exact a.property⟩

def group (a : Vertex v) : Component v := Quot.mk _ a

lemma switch_group (a : Vertex v) : group (switchSide a) = group a := by
  apply Quot.sound
  change side a.val ⊆ a.val ∨ side a.val = a.valᶜ
  unfold side
  split <;> simp

def representative (c : Component v) : Vertex v := Classical.choose (Quot.exists_rep c)

lemma represents (c : Component v) : group (switchSide (representative c)) = c :=
  (switch_group _).trans (Classical.choose_spec (Quot.exists_rep c))

def pick (c : Component v) := face (representative c).val

lemma connected {a b : Component v} (sub : pick a ⊆ pick b) : a = b := by
  have e : group (switchSide (representative a)) = group (switchSide (representative b)) :=
    Quot.sound (Or.inl (face_sub sub))
  exact (represents a).symm.trans (e.trans (represents b))

lemma crossing {a b : Component v} (dis : Disjoint (pick a) (pick b)) : a = b := by
  let x := switchSide (representative a)
  let y := switchSide (representative b)
  have e : group x = group (other y) := Quot.sound (Or.inl (face_sep dis))
  have f : group (other y) = group y := Quot.sound (Or.inr rfl)
  exact (represents a).symm.trans (e.trans (f.trans (represents b)))

lemma pick_ne (hv : v ∅ = 0) (c : Component v) : pick c ≠ ∅ := by
  intro eq
  have e : (switchSide (representative c)).val = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro (_|i) hi
    · exact omit_none _ hi
    · have a : i ∈ pick c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
      simp [eq] at a
  exact (switchSide (representative c)).property (by rw [e]; simp [d,hv])

lemma finite_components (v : Game (Player m)) : Finite (Component v) :=
  Finite.of_surjective (Quot.mk (edge v)) Quot.exists_rep

def width (m : ℕ) := m.choose (m/2+1)

theorem upper (hm : 0 < m) (hv : v ∅ = 0) : Nat.card (Component v) ≤ width m := by
  have fc := finite_components v
  let inst := Fintype.ofFinite (Component v)
  let A := Finset.univ.image (pick (v:=v))
  have inj : Function.Injective (pick (v:=v)) := fun _ _ eq => connected eq.le
  have sz : A.card = Nat.card (Component v) := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Nat.card_eq_fintype_card]
  rw [←sz]
  apply Milner.milner hm
  · intro S hS T hT dis
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hT
    rw [crossing dis] at dis
    exact pick_ne hv b (disjoint_self.mp dis)
  · intro S hS T hT diff sub
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hT
    exact diff (congrArg pick (connected sub))

def exampleGame (m : ℕ) : Game (Player m) := fun A =>
  3 * (A.toFinset.card : ℝ) + if (face A).card = m/2+1 then 1 else 0

lemma zero (m : ℕ) : exampleGame m ∅ = 0 := by simp [exampleGame,face,side]

lemma total (m : ℕ) :
    exampleGame m Set.univ = 3 * (Fintype.card (Player m):ℝ) := by
  simp [exampleGame,face,side]

lemma d_example (A : Set (Player m)) :
    d (exampleGame m) A = if (face A).card = m/2+1 then 2 else 0 := by
  rw [d,total]
  unfold exampleGame
  rw [face_compl,Set.toFinset_compl]
  have h : (A.toFinset.card:ℝ) + A.toFinsetᶜ.card = Fintype.card (Player m) := by
    exact_mod_cast Finset.card_add_card_compl A.toFinset
  split <;> linarith

lemma increasing (m : ℕ) : StrictMono (exampleGame m) := by
  intro A B lt
  have e : (A.toFinset.card:ℝ)+1 ≤ B.toFinset.card := by
    exact_mod_cast Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr lt)
  unfold exampleGame
  split_ifs <;> linarith

lemma active (a : Vertex (exampleGame m)) : (face a.val).card = m/2+1 := by
  by_contra ne
  exact a.property (by simp [d_example,ne])

lemma agree_face {a b : Vertex (exampleGame m)} (h : edge (exampleGame m) a b) :
    face a.val = face b.val := by
  rcases h with sub|he
  · have sa := active a
    have sb := active b
    by_cases ha : none ∈ a.val
    · have hb := sub ha
      symm
      apply Finset.eq_of_subset_of_card_le _ (by omega)
      intro i hi
      simp [face,side,ha,hb] at hi ⊢
      exact fun h => hi (sub h)
    by_cases hb : none ∈ b.val
    · have dis : Disjoint (face a.val) (face b.val) := by
        apply Finset.disjoint_left.mpr
        intro i hi hj
        simp [face,side,ha,hb] at hi hj
        exact hj (sub hi)
      have e := card_finset_fin_le (face a.val ∪ face b.val)
      rw [Finset.card_union_of_disjoint dis] at e
      omega
    · apply Finset.eq_of_subset_of_card_le _ (by omega)
      intro i hi
      simp [face,side,ha,hb] at hi ⊢
      exact sub hi
  · rw [he,face_compl]

def readFace : Component (exampleGame m) → Finset (Fin m) :=
  Quot.lift (fun a => face a.val) (fun _ _ h => agree_face h)

def liftSet (S : Finset (Fin m)) : Set (Player m) := {j | ∃ i ∈ S, some i = j}

lemma lift_face (S : Finset (Fin m)) : face (liftSet S) = S := by
  ext i
  simp [face,side,liftSet]

lemma large (m : ℕ) : width m ≤ Nat.card (Component (exampleGame m)) := by
  have fc := finite_components (exampleGame m)
  let level := (Finset.univ : Finset (Fin m)).powersetCard (m/2+1)
  have good (S : ↥level) : d (exampleGame m) (liftSet S.val) ≠ 0 := by
    rw [d_example,lift_face,ite_eq_left (Finset.mem_powersetCard.mp S.property).2]
    norm_num
  let encode (S : ↥level) : Component (exampleGame m) := group ⟨liftSet S.val,good S⟩
  have decode (S : ↥level) : readFace (encode S) = S.val := lift_face _
  have inj : Function.Injective encode := by
    intro S T he
    exact Subtype.ext ((decode S).symm.trans ((congrArg readFace he).trans (decode T)))
  simpa [level,width] using Nat.card_le_card_of_injective encode inj

/-- The component bound, attained by a normalized strictly increasing game. -/
theorem extremal (hm : 0 < m) :
    (∀ w : Game (Player m), w ∅ = 0 → Nat.card (Component w) ≤ width m) ∧
    ∃ w : Game (Player m), w ∅ = 0 ∧ StrictMono w ∧ Nat.card (Component w) = width m :=
  ⟨fun _ => upper hm,exampleGame m,zero m,increasing m,le_antisymm (upper hm (zero m)) (large m)⟩

#print axioms extremal
end Identification.Extremal
