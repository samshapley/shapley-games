module
public import Shapley.Identification.Supports
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
open Finset Metric
open scoped Classical
noncomputable section
namespace Identification.Cube

/-!
# The recovery theorem in the observed metric

This is the ordinary Hausdorff distance of finite nonempty sets of real
payments. The two-direction square test follows from the four-distinct-edge
test in the manuscript. Adding a fixed payment to every coordinate shows
that the coefficient in the reconstruction estimate cannot be reduced.
-/

variable {P : Type} [DecidableEq P] {v w : Game P} {η : ℝ}

def support (v : Game P) (i : P) : Set ℝ := {x | ∃ A, i ∉ A ∧ inc v i A = x}

lemma nonempty_support (v : Game P) (i : P) : (support v i).Nonempty :=
  ⟨inc v i ∅,∅,notMem_empty _,rfl⟩

lemma finite_support [Fintype P] (v : Game P) (i : P) : (support v i).Finite := by
  apply (Set.finite_range (inc v i)).subset
  rintro _ ⟨A,_,rfl⟩
  exact ⟨A,rfl⟩

def Nearby (v w : Game P) (η : ℝ) : Prop :=
  ∀ i, hausdorffDist (support v i) (support w i) ≤ η

lemma observed [Fintype P] (h : Nearby v w η) : Observed v w η := by
  intro i A hi
  have fs := (finite_support v i).isCompact
  have ft := (finite_support w i).isCompact
  have ok := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (nonempty_support v i) (nonempty_support w i) fs.isBounded ft.isBounded
  have x : inc v i A ∈ support v i := ⟨A,hi,rfl⟩
  have near := (infDist_le_hausdorffDist_of_mem x ok).trans (h i)
  obtain ⟨y,⟨B,hB,rfl⟩,e⟩ := ft.exists_infDist_eq_dist (nonempty_support w i) (inc v i A)
  rw [e,dist_comm,Real.dist_eq] at near
  exact ⟨B,hB,near⟩

lemma nearby_iff [Fintype P] (hη : 0 ≤ η) :
    Nearby v w η ↔ Observed v w η ∧ Observed w v η := by
  constructor
  · intro h
    exact ⟨observed h,observed (fun i => by rw [hausdorffDist_comm]; exact h i)⟩
  · rintro ⟨a,b⟩ i
    apply hausdorffDist_le_of_mem_dist hη
    · rintro x ⟨A,hA,rfl⟩
      obtain ⟨B,hB,d⟩ := a i A hA
      exact ⟨_,⟨B,hB,rfl⟩,by rw [dist_comm,Real.dist_eq]; exact d⟩
    · rintro x ⟨A,hA,rfl⟩
      obtain ⟨B,hB,d⟩ := b i A hA
      exact ⟨_,⟨B,hB,rfl⟩,by rw [dist_comm,Real.dist_eq]; exact d⟩

abbrev Arrow (P : Type) := {a : P × Finset P // a.1 ∉ a.2}

def expression (v : Game P) (a b c d : Arrow P) :=
  inc v a.val.1 a.val.2 + inc v b.val.1 b.val.2 -
    inc v c.val.1 c.val.2 - inc v d.val.1 d.val.2

structure PaperSeparated (v : Game P) (η : ℝ) : Prop where
  distinct : ∀ i A B, i ∉ A → i ∉ B → A ≠ B →
    2*η < |inc v i A - inc v i B|
  formal : ∀ a b c d : Arrow P, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    |expression v a b c d| ≤ 4*η → ∀ u, expression u a b c d = 0

lemma PaperSeparated.restrict (p : PaperSeparated v η) : Separated v η := by
  refine ⟨p.distinct,?_⟩
  intro i j A B C D ne ha hb hc hd ab cd le u
  let a : Arrow P := ⟨(i,B),hb⟩
  let b : Arrow P := ⟨(j,C),hc⟩
  let c : Arrow P := ⟨(i,A),ha⟩
  let d : Arrow P := ⟨(j,D),hd⟩
  have h (x : Game P) : expression x a b c d = curl x i j A B C D := by
    simp only [a,b,c,d,expression,curl]
    ring
  rw [←h] at le ⊢
  apply p.formal _ _ _ _ _ _ _ _ _ _ le u <;>
    simp [a,b,c,d,ne,Ne.symm ne,Ne.symm ab,cd]

variable [Fintype P]

/-- The original separation and distance conditions imply the stated bound. -/
theorem hausdorff_recovery (hv : v ∅ = 0) (hw : w ∅ = 0)
    (sep : PaperSeparated v η) (h : Nearby v w η) :
    ∃ u, (u = v ∨ u = dual v) ∧ ∀ S, |w S - u S| ≤ (S.card:ℝ) * η :=
  recovery hv hw sep.restrict (observed h)

def shift (v : Game P) (η : ℝ) : Game P := fun S => v S + S.card * η

omit [Fintype P] in
lemma shift_inc (v : Game P) (η : ℝ) (i : P) (S : Finset P) (h : i ∉ S) :
    inc (shift v η) i S = inc v i S + η := by
  simp only [inc,shift,card_insert_of_notMem h,Nat.cast_add,Nat.cast_one]
  ring

theorem attained (hv : v ∅ = 0) (hn : 0 ≤ η) :
    (shift v η) ∅ = 0 ∧ Nearby v (shift v η) η ∧
      (∀ S, |shift v η S - v S| = (S.card:ℝ)*η) ∧
      (∀ u, (u = v ∨ u = dual v) →
        |shift v η univ - u univ| = (Fintype.card P:ℝ)*η) := by
  have all (S : Finset P) : |shift v η S - v S| = (S.card:ℝ)*η := by
    rw [shift,add_sub_cancel_left,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hn)]
  refine ⟨by simp [shift,hv],?_,all,?_⟩
  · apply (nearby_iff hn).mpr
    constructor
    · intro i S hi
      exact ⟨S,hi,by rw [shift_inc _ _ _ _ hi,add_sub_cancel_left,abs_of_nonneg hn]⟩
    · intro i S hi
      exact ⟨S,hi,by rw [abs_sub_comm,shift_inc _ _ _ _ hi,add_sub_cancel_left,abs_of_nonneg hn]⟩
  · rintro _ (rfl|rfl) <;> simpa [dual,hv] using all univ

#print axioms nearby_iff
#print axioms hausdorff_recovery
#print axioms attained
end Identification.Cube
