module
public import Shapley.Identification.Extremal
public import Shapley.Identification.Graph
public import Mathlib.Data.Set.Card

@[expose] public section
open Set
open scoped Classical
noncomputable section
namespace Identification.Extremal

/-!
# Maximum ambiguity on any finite labeled population

All games in the attaining class are strictly increasing. Relabeling the
players gives a bijection on the complete observation classes, including
games that were not assumed increasing.
-/

variable {P Q : Type} {v w : Game P}

def rename (e : P ≃ Q) (v : Game P) : Game Q := fun B => v (e ⁻¹' B)

lemma back (e : P ≃ Q) (v : Game P) : rename e.symm (rename e v) = v := by
  funext A
  have h : e ⁻¹' (e.symm ⁻¹' A) = A := by ext; simp
  exact congrArg v h

lemma rename_zero (e : P ≃ Q) (h : v ∅ = 0) : rename e v ∅ = 0 := h

lemma rename_law [Nonempty P] (e : P ≃ Q) (hv : v ∅ = 0) (hw : w ∅ = 0)
    (h : SameLaw v w) : SameLaw (rename e v) (rename e w) := by
  have a := (classification hv hw).mp h
  exact DataAgree.sufficient ⟨a.total,fun B => a.diff (e ⁻¹' B),
    fun A B ab => a.prod (e ⁻¹' A) (e ⁻¹' B) (preimage_mono ab)⟩

def forward [Nonempty P] (e : P ≃ Q) (hv : v ∅ = 0) : Fiber v → Fiber (rename e v) :=
  fun a => ⟨rename e a.val,rename_zero e a.property.1,
    rename_law e hv a.property.1 a.property.2⟩

def relabel [Nonempty P] [Nonempty Q] (e : P ≃ Q) (hv : v ∅ = 0) :
    Fiber v ≃ Fiber (rename e v) where
  toFun := forward e hv
  invFun a := ⟨rename e.symm a.val,rename_zero e.symm a.property.1,by
    have t := rename_law e.symm (rename_zero e hv) a.property.1 a.property.2
    rwa [back] at t⟩
  left_inv a := Subtype.ext (back e a.val)
  right_inv a := Subtype.ext (back e.symm a.val)

lemma preserve_strict (e : P ≃ Q) (h : StrictMono v) : StrictMono (rename e v) := by
  intro A B lt
  apply h
  refine ⟨preimage_mono lt.1,?_⟩
  intro r
  apply lt.2
  intro j hj
  obtain ⟨i,rfl⟩ := e.surjective j
  exact @r i hj

lemma interval {m : ℕ} (a : Fiber (exampleGame m)) (A : Set (Player m)) :
    3*(A.toFinset.card:ℝ)-1 ≤ a.val A ∧ a.val A ≤ 3*(A.toFinset.card:ℝ)+1 := by
  have h := (classification (zero m) a.property.1).mp a.property.2
  have e := congrFun (recover h) A
  have c : (A.toFinset.card:ℝ)+Aᶜ.toFinset.card = Fintype.card (Player m) := by
    rw [Set.toFinset_compl]
    exact_mod_cast Finset.card_add_card_compl A.toFinset
  rw [←e,twist]
  split
  · rw [dual,total,exampleGame]
    rw [← c]
    simp only [← Set.ncard_eq_toFinset_card']
    split <;> constructor <;> linarith
  rw [exampleGame]
  split <;> constructor <;> linarith

lemma all_increasing {m : ℕ} (a : Fiber (exampleGame m)) : StrictMono a.val := by
  intro A B lt
  have k : (A.toFinset.card:ℝ)+1 ≤ B.toFinset.card := by
    exact_mod_cast Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr lt)
  linarith [(interval a A).2,(interval a B).1]

theorem maximum [Fintype P] (n : 2 ≤ Fintype.card P) :
    let r := 2 ^ width (Fintype.card P - 1)
    (∀ v : Game P, v ∅ = 0 → Nat.card (Fiber v) ≤ r) ∧
    ∃ v : Game P, v ∅ = 0 ∧ Nat.card (Fiber v) = r ∧
      ∀ w : Fiber v, StrictMono w.val := by
  let : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  let m := Fintype.card P - 1
  have pos : 0 < m := by unfold m; omega
  have size : Fintype.card (Player m) = Fintype.card P := by
    rw [Fintype.card_option,Fintype.card_fin]
    unfold m
    omega
  let e : Player m ≃ P := Fintype.equivOfCardEq size
  constructor
  · intro v hv
    rw [Nat.card_congr (relabel e.symm hv),ambiguity (rename_zero e.symm hv)]
    exact Nat.pow_le_pow_right (by decide) (upper pos (rename_zero e.symm hv))
  refine ⟨rename e (exampleGame m),rename_zero e (zero m),?_,?_⟩
  · rw [←Nat.card_congr (relabel e (zero m)),ambiguity (zero m),
      le_antisymm (upper pos (zero m)) (large m)]
  intro w
  obtain ⟨a,rfl⟩ := (relabel e (zero m)).surjective w
  exact preserve_strict e (all_increasing a)

#print axioms all_increasing
#print axioms maximum
end Identification.Extremal
