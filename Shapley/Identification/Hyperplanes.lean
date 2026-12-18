module
public import Shapley.Identification.Supports
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Identification.Cube

/-!
# Genericity in the normalized game space

Remove finitely many proper linear hyperplanes. All the remaining
games have a strictly positive separation margin. We work directly
in the subspace where the empty coalition has value zero.
-/

section Avoidance
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

lemma open_dense (s : Finset (V →ₗ[ℝ] ℝ)) (nz : ∀ f ∈ s, f ≠ 0) :
    IsOpen {x : V | ∀ f ∈ s, f x ≠ 0} ∧ Dense {x : V | ∀ f ∈ s, f x ≠ 0} := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert f s _ ih =>
    obtain ⟨o,d⟩ := ih (fun g hg => nz g (mem_insert_of_mem hg))
    have op : IsOpen {x : V | f x ≠ 0} :=
      isOpen_ne_fun f.continuous_of_finiteDimensional continuous_const
    have dens : Dense {x : V | f x ≠ 0} := by
      change Dense (↑(LinearMap.ker f) : Set V)ᶜ
      rw [←interior_eq_empty_iff_dense_compl]
      by_contra ne
      exact nz f (mem_insert_self ..) (LinearMap.ker_eq_top.mp
        ((LinearMap.ker f).eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr ne)))
    have eq : {x : V | ∀ g ∈ insert f s, g x ≠ 0} =
        {x : V | f x ≠ 0} ∩ {x : V | ∀ g ∈ s, g x ≠ 0} := by
      ext x
      simp
    rw [eq]
    exact ⟨op.inter o,dens.inter_of_isOpen_left d op⟩
end Avoidance

def normalized (P : Type) : Submodule ℝ (Game P) where
  carrier := {v | v ∅ = 0}
  zero_mem' := rfl
  add_mem' := by
    intro u v hu hv
    change u ∅ = 0 at hu
    change v ∅ = 0 at hv
    change (u+v) ∅ = 0
    simp [hu,hv]
  smul_mem' := by
    intro a v hv
    change v ∅ = 0 at hv
    change (a • v) ∅ = 0
    simp [hv]

abbrev Space (P : Type) := ↥(normalized P)
abbrev Edge (P : Type) := P × Finset P
abbrev Form (P : Type) := Space P →ₗ[ℝ] ℝ

variable {P : Type} [DecidableEq P]

def line (e : Edge P) : Form P where
  toFun v := inc v.val e.1 e.2
  map_add' v w := by
    change inc (v.val+w.val) _ _ = inc v.val _ _ + inc w.val _ _
    simp only [inc,Pi.add_apply]
    ring
  map_smul' a v := by
    change inc (a • v.val) _ _ = a * inc v.val _ _
    simp only [inc,Pi.smul_apply,smul_eq_mul]
    ring

def four (a b c d : Edge P) : Form P := line a + line b - line c - line d

def recenter (v : Game P) : Space P :=
  ⟨fun S => v S - v ∅,show v ∅ - v ∅ = 0 by ring⟩

lemma inc_recenter (v : Game P) (e : Edge P) :
    line e (recenter v) = inc v e.1 e.2 := by
  change v (insert e.1 e.2) - v ∅ - (v e.2 - v ∅) = v (insert e.1 e.2) - v e.2
  ring

lemma distinct_lines (i : P) {A B : Finset P} (ha : i ∉ A) (hb : i ∉ B) (h : A ≠ B) :
    line (i,A) - line (i,B) ≠ 0 := by
  let f : Game P := fun S => if i ∈ S ∧ S.erase i = A then 1 else 0
  intro eq
  have r := DFunLike.congr_fun eq (recenter f)
  simp [inc_recenter,inc,f,ha,hb,Ne.symm h] at r

variable [Fintype P]

/-- Some redundant comparisons are included. Zero functionals are removed
before any value is tested. -/
def planes (P : Type) [Fintype P] [DecidableEq P] : Finset (Form P) :=
  ((univ.image fun e : Edge P × Edge P => line e.1 - line e.2) ∪
    (univ.image fun q : Edge P × Edge P × Edge P × Edge P =>
       four q.1 q.2.1 q.2.2.1 q.2.2.2)).erase 0

def genericSet (P : Type) [Fintype P] [DecidableEq P] : Set (Space P) :=
  {v | ∀ l ∈ planes P, l v ≠ 0}

lemma proper (P : Type) [Fintype P] [DecidableEq P] :
    ∀ l ∈ planes P, LinearMap.ker l ≠ ⊤ := by
  intro l hl eq
  exact (mem_erase.mp hl).1 (LinearMap.ker_eq_top.mp eq)

theorem generic (P : Type) [Fintype P] [DecidableEq P] :
    IsOpen (genericSet P) ∧ Dense (genericSet P) :=
  open_dense (planes P) (fun _ hl => (mem_erase.mp hl).1)

def Gap (v : Space P) (η : ℝ) : Prop := ∀ l ∈ planes P, 4*η < |l v|

theorem margin {v : Space P} (h : v ∈ genericSet P) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ≤ η₀, Gap v η := by
  by_cases hs : (planes P).Nonempty
  · obtain ⟨l,hl,least⟩ := exists_min_image (planes P) (fun f => |f v|) hs
    have pos := abs_pos.mpr (h l hl)
    refine ⟨|l v| / 8,by linarith,?_⟩
    intro η hη f hf
    exact lt_of_lt_of_le (by linarith) (least f hf)
  exact ⟨1,one_pos,fun _ _ l hl => (hs ⟨l,hl⟩).elim⟩

lemma gaps_distinct {v : Space P} {η : ℝ} (g : Gap v η) (hη : 0 ≤ η)
    (i : P) (A B : Finset P) (ha : i ∉ A) (hb : i ∉ B) (h : A ≠ B) :
    2 * η < |inc v.val i A - inc v.val i B| := by
  have mem : line (i,A) - line (i,B) ∈ planes P := by
    apply mem_erase.mpr
    exact ⟨distinct_lines i ha hb h,mem_union_left _
      (mem_image.mpr ⟨((i,A),(i,B)),mem_univ _,rfl⟩)⟩
  exact lt_of_le_of_lt (by linarith : 2 * η ≤ 4 * η) (g _ mem)

lemma gaps_four {v : Space P} {η : ℝ} (g : Gap v η) (a b c d : Edge P)
    (h : |four a b c d v| ≤ 4 * η) : four a b c d = 0 := by
  by_contra ne
  exact h.not_gt (g _ (mem_erase.mpr ⟨ne,mem_union_right _
    (mem_image.mpr ⟨(a,b,c,d),mem_univ _,rfl⟩)⟩))

theorem separated {v : Space P} {η : ℝ} (g : Gap v η) (hη : 0 ≤ η) :
    Separated v.val η := by
  refine ⟨gaps_distinct g hη,?_⟩
  intro i j A B C D _ _ _ _ _ _ _ bound u
  have eq (x : Space P) :
      four (i,B) (j,C) (i,A) (j,D) x = curl x.val i j A B C D := by
    change inc x.val i B + inc x.val j C - inc x.val i A - inc x.val j D = _
    unfold curl
    ring
  rw [←eq] at bound
  have r := DFunLike.congr_fun (gaps_four g _ _ _ _ bound) (recenter u)
  simp only [four,LinearMap.sub_apply,LinearMap.add_apply,inc_recenter,
    LinearMap.zero_apply] at r
  unfold curl
  linarith

/-- An open dense set of normalized games admits a positive noise radius. -/
theorem generic_recovery (v : Space P) (h : v ∈ genericSet P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η, 0 ≤ η → η ≤ δ → ∀ w : Game P, w ∅ = 0 →
      Observed v.val w η → ∃ u, (u = v.val ∨ u = dual v.val) ∧
        ∀ S, |w S - u S| ≤ (S.card:ℝ)*η := by
  obtain ⟨δ,hδ,g⟩ := margin h
  exact ⟨δ,hδ,fun η a b _ hw ob =>
    recovery v.property hw (separated (g η b) a) ob⟩

#print axioms proper
#print axioms generic
#print axioms generic_recovery
end Identification.Cube
