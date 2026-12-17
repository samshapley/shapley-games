module
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Identification.Cube

/-!
# Recovering a game or its dual without forming groups

For each labeled coordinate we require that every edge of v has a
nearby edge in w. Only this one direction of the Hausdorff bound is
needed. For the four-edge test it suffices to examine two edges in
each of two distinct directions.
-/

abbrev Game (P : Type) := Finset P → ℝ
variable {P : Type} [DecidableEq P]

def inc (v : Game P) (i : P) (A : Finset P) := v (insert i A) - v A

def curl (v : Game P) (i j : P) (A B C D : Finset P) :=
  inc v i B - inc v i A - (inc v j D - inc v j C)

structure Separated (v : Game P) (η : ℝ) : Prop where
  distinct : ∀ i A B, i ∉ A → i ∉ B → A ≠ B →
    2*η < |inc v i A - inc v i B|
  rigid : ∀ i j A B C D, i ≠ j → i ∉ A → i ∉ B → j ∉ C → j ∉ D →
    A ≠ B → C ≠ D → |curl v i j A B C D| ≤ 4*η →
    ∀ u, curl u i j A B C D = 0

def Observed (v w : Game P) (η : ℝ) : Prop :=
  ∀ i A, i ∉ A → ∃ B, i ∉ B ∧ |inc w i B - inc v i A| ≤ η

structure Matching (v w : Game P) (η : ℝ) where
  f : P → Finset P → Finset P
  omit_self : ∀ i A, i ∉ f i A
  inj : ∀ i A B, i ∉ A → i ∉ B → f i A = f i B → A = B
  near : ∀ i A, i ∉ A → |inc w i A - inc v i (f i A)| ≤ η

variable {v w : Game P} {η : ℝ}

lemma matching [Fintype P] (h : Separated v η) (obs : Observed v w η) :
    Nonempty (Matching v w η) := by
  let C := fun i : P => {A : Finset P // i ∉ A}
  have chooseEdge (i : P) (A : C i) : ∃ B : C i, |inc w i B.val - inc v i A.val| ≤ η := by
    obtain ⟨B,hB,d⟩ := obs i A.val A.property
    exact ⟨⟨B,hB⟩,d⟩
  choose g hg using chooseEdge
  have inj (i : P) : Function.Injective (g i) := by
    intro A B e
    apply Subtype.ext
    by_contra ne
    have d := h.distinct i _ _ A.property B.property ne
    have a := abs_le.mp (hg i A)
    have b := abs_le.mp (hg i B)
    rw [e] at a
    exact d.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
  let b (i : P) : C i ≃ C i :=
    Equiv.ofBijective (g i) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj i,rfl⟩)
  let c (i : P) (A : Finset P) : C i := ⟨A.erase i,by simp⟩
  refine ⟨fun i A => ((b i).symm (c i A)).val, fun i A => ((b i).symm (c i A)).property,
    ?_,?_⟩
  · intro i A B hi hj e
    have eq := (b i).symm.injective (Subtype.ext e)
    have : A.erase i = B.erase i := congrArg Subtype.val eq
    simpa [erase_eq_of_notMem hi,erase_eq_of_notMem hj] using this
  · intro i A hi
    have e : g i ((b i).symm (c i A)) = c i A := (b i).apply_symm_apply _
    have hd := hg i ((b i).symm (c i A))
    rw [e] at hd
    simpa only [c,erase_eq_of_notMem hi] using hd

variable (m : Matching v w η)

lemma square (h : Separated v η) {i j : P} {S : Finset P}
    (ne : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) (u : Game P) :
    inc u i (m.f i (insert j S)) - inc u i (m.f i S) =
      inc u j (m.f j (insert i S)) - inc u j (m.f j S) := by
  have ai : i ∉ insert j S := by simp [ne,hi]
  have aj : j ∉ insert i S := by simp [ne.symm,hj]
  have di : m.f i S ≠ m.f i (insert j S) := by
    intro e
    have eq := m.inj i _ _ hi ai e
    exact hj (by rw [eq]; simp)
  have dj : m.f j S ≠ m.f j (insert i S) := by
    intro e
    have eq := m.inj j _ _ hj aj e
    exact hi (by rw [eq]; simp)
  apply sub_eq_zero.mp
  apply h.rigid i j _ _ _ _ ne (m.omit_self _ _) (m.omit_self _ _)
    (m.omit_self _ _) (m.omit_self _ _) di dj _ u
  have a := abs_le.mp (m.near _ _ hi)
  have b := abs_le.mp (m.near _ _ hj)
  have c := abs_le.mp (m.near _ _ ai)
  have d := abs_le.mp (m.near _ _ aj)
  have e : inc w i (insert j S) - inc w i S = inc w j (insert i S) - inc w j S := by
    unfold inc
    rw [insert_comm i j]
    ring
  unfold curl
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def test (i k : P) : Game P := fun A => if i ∈ A ∧ k ∈ A then 1 else 0
def test3 (i j k : P) : Game P := fun A => if i ∈ A ∧ j ∈ A ∧ k ∈ A then 1 else 0

lemma fixed (h : Separated v η) {i j k : P} {S : Finset P}
    (ne : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) (ki : k ≠ i) (kj : k ≠ j) :
    k ∈ m.f i (insert j S) ↔ k ∈ m.f i S := by
  have e := square m h ne hi hj (test i k)
  simp [inc,test,ne,ki,kj,m.omit_self] at e
  by_cases a : k ∈ m.f i (insert j S) <;> by_cases b : k ∈ m.f i S <;>
    simp [a,b] at e ⊢

lemma change_bit (h : Separated v η) {i j : P} {S : Finset P}
    (ne : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) :
    j ∈ m.f i (insert j S) ↔ j ∉ m.f i S := by
  have di : m.f i S ≠ m.f i (insert j S) := by
    intro e
    have a := m.inj i S (insert j S) hi (by simp [ne,hi]) e
    exact hj (by rw [a]; simp)
  have a : ¬ (j ∈ m.f i (insert j S) ↔ j ∈ m.f i S) := by
    intro e
    apply di
    ext k
    by_cases ki : k = i
    · subst k; simp [m.omit_self]
    by_cases kj : k = j
    · subst k; exact e.symm
    exact (fixed m h ne hi hj ki kj).symm
  tauto


/-- The orientations of adjacent coordinate directions must agree. -/
lemma paired (h : Separated v η) {i j : P} (ne : i ≠ j) :
    j ∈ m.f i ∅ ↔ i ∈ m.f j ∅ := by
  have e := square m h ne (notMem_empty i) (notMem_empty j) (test i j)
  have a := change_bit m h ne (notMem_empty i) (notMem_empty j)
  have b := change_bit m h ne.symm (notMem_empty j) (notMem_empty i)
  change j ∈ m.f i {j} ↔ j ∉ m.f i ∅ at a
  change i ∈ m.f j {i} ↔ i ∉ m.f j ∅ at b
  simp [inc,test,m.omit_self,a,b,ne,ne.symm] at e
  by_cases s : j ∈ m.f i ∅ <;> by_cases t : i ∈ m.f j ∅ <;>
    simp [s,t] <;> norm_num [s,t] at e

/-- The matched square has a single setting for all other coordinates. -/
lemma common (h : Separated v η) {i j k : P} (ki : k ≠ i) (kj : k ≠ j) :
    k ∈ m.f i ∅ ↔ k ∈ m.f j ∅ := by
  by_cases ne : i = j
  · rw [ne]
  have ne : i ≠ j := ne
  have e := square m h ne (notMem_empty i) (notMem_empty j) (test3 i j k)
  have a := change_bit m h ne (notMem_empty i) (notMem_empty j)
  have b := change_bit m h ne.symm (notMem_empty j) (notMem_empty i)
  have a' := fixed m h ne (notMem_empty i) (notMem_empty j) ki kj
  have b' := fixed m h ne.symm (notMem_empty j) (notMem_empty i) kj ki
  change j ∈ m.f i {j} ↔ j ∉ m.f i ∅ at a
  change i ∈ m.f j {i} ↔ i ∉ m.f j ∅ at b
  change k ∈ m.f i {j} ↔ k ∈ m.f i ∅ at a'
  change k ∈ m.f j {i} ↔ k ∈ m.f j ∅ at b'
  simp [inc,test3,m.omit_self,a,b,a',b',ne,ne.symm,ki,kj,paired m h ne] at e
  by_cases s : k ∈ m.f i ∅ <;> by_cases t : k ∈ m.f j ∅ <;>
    by_cases u : i ∈ m.f j ∅ <;> simp [s,t] <;> norm_num [s,t,u] at e

lemma same_start (h : Separated v η) :
    (∀ i j, j ≠ i → j ∉ m.f i ∅) ∨ (∀ i j, j ≠ i → j ∈ m.f i ∅) := by
  by_cases e : ∀ i j, j ≠ i → j ∉ m.f i ∅
  · exact Or.inl e
  right
  push Not at e
  obtain ⟨a,b,hb,yes⟩ := e
  intro i j ji
  by_cases jb : j = b
  · subst j; exact (common m h hb ji).mp yes
  · have k := (common m h hb (Ne.symm jb)).mp yes
    exact (common m h jb ji).mp ((paired m h jb).mp k)

lemma propagate (h : Separated v η) {i j : P} (ji : j ≠ i) (S : Finset P) (hi : i ∉ S) :
    (j ∈ m.f i S ↔ (j ∈ S ↔ j ∉ m.f i ∅)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    simp only [mem_insert,not_or] at hi
    by_cases e : j = k
    · subst k
      rw [change_bit m h ji.symm hi.2 hk,mem_insert,ih hi.2]
      simp [hk]
    · rw [fixed m h hi.1 hi.2 hk ji e,mem_insert,ih hi.2]
      simp [e]

variable [Fintype P]

def dual (v : Game P) (A : Finset P) := v univ - v (univ \ A)

include m in
lemma directions (h : Separated v η) :
    ∃ u : Game P, (u = v ∨ u = dual v) ∧
      ∀ i S, i ∉ S → |inc w i S - inc u i S| ≤ η := by
  rcases same_start m h with no|yes
  · refine ⟨v,.inl rfl,?_⟩
    intro i S hi
    have eq : m.f i S = S := by
      ext j
      by_cases ji : j = i
      · subst j; simp [m.omit_self,hi]
      · simp [propagate m h ji S hi,no i j ji]
    simpa only [eq] using m.near i S hi
  · refine ⟨dual v,.inr rfl,?_⟩
    intro i S hi
    have eq : m.f i S = univ \ insert i S := by
      ext j
      by_cases ji : j = i
      · subst j; simp [m.omit_self]
      · simp [propagate m h ji S hi,yes i j ji,ji]
    have eq' : insert i (m.f i S) = univ \ S := by
      rw [eq]
      ext j
      by_cases ji : j = i <;> simp [ji,hi]
    have g : inc v i (m.f i S) = inc (dual v) i S := by
      simp only [inc,dual,eq']
      rw [eq]
      ring
    exact g ▸ m.near i S hi

omit [Fintype P] in
lemma telescope {u w : Game P} (hu : u ∅ = 0) (hw : w ∅ = 0)
    (e : ∀ i S, i ∉ S → |inc w i S - inc u i S| ≤ η) (S : Finset P) :
    |w S - u S| ≤ (S.card:ℝ)*η := by
  induction S using Finset.induction_on with
  | empty => simp [hu,hw]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    have h := abs_le.mp (e i S hi)
    have g := abs_le.mp ih
    unfold inc at h
    exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Generic reconstruction with deterministic error control. -/
theorem recovery (hv : v ∅ = 0) (hw : w ∅ = 0)
    (h : Separated v η) (obs : Observed v w η) :
    ∃ u : Game P, (u = v ∨ u = dual v) ∧ ∀ S, |w S - u S| ≤ (S.card:ℝ)*η := by
  obtain ⟨m⟩ := matching h obs
  obtain ⟨u,h1,h2⟩ := directions m h
  have hu : u ∅ = 0 := by rcases h1 with rfl|rfl; exact hv; simp [dual]
  exact ⟨u,h1,telescope hu hw h2⟩

theorem exact_recovery (hv : v ∅ = 0) (hw : w ∅ = 0)
    (h : Separated v 0) (obs : Observed v w 0) : w = v ∨ w = dual v := by
  obtain ⟨u,hu,est⟩ := recovery hv hw h obs
  have eq : w = u := funext fun S => sub_eq_zero.mp
    (abs_nonpos_iff.mp (by simpa using est S))
  rwa [eq]

#print axioms recovery
#print axioms exact_recovery
end Identification.Cube
