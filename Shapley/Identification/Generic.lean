module
public import Shapley.Identification.Hyperplanes
public import Shapley.Identification.Hausdorff
public import Shapley.Identification.Reversal
public import Mathlib.Data.Set.Subsingleton

@[expose] public section
open scoped Classical
noncomputable section
namespace Identification

/-!
# Two generic inverse theorems

The ungrouped theorem uses sets of payments, with neither frequencies nor
arrival times. For grouped observations one fixed singleton suffices to
define an exceptional hyperplane. All topological claims are relative to
the normalized vector space.
-/

namespace Cube
open Finset
variable {P : Type} [DecidableEq P] [Fintype P]

theorem paper_separation {v : Space P} {η : ℝ} (g : Gap v η) (hη : 0 ≤ η) :
    PaperSeparated v.val η := by
  refine ⟨gaps_distinct g hη,?_⟩
  intro a b c d _ _ _ _ _ _ low u
  have z := gaps_four g a.val b.val c.val d.val low
  have r := DFunLike.congr_fun z (recenter u)
  simpa only [four,LinearMap.sub_apply,LinearMap.add_apply,inc_recenter,
    LinearMap.zero_apply,expression] using r

theorem stable_generic (v : Space P) (h : v ∈ genericSet P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η, 0 ≤ η → η ≤ δ → PaperSeparated v.val η ∧
      ∀ w : Game P, w ∅ = 0 → Nearby v.val w η →
        ∃ u, (u = v.val ∨ u = dual v.val) ∧ ∀ S, |w S-u S| ≤ (S.card:ℝ)*η := by
  obtain ⟨δ,p,g⟩ := margin h
  refine ⟨δ,p,?_⟩
  intro η a b
  have s := paper_separation (g η b) a
  exact ⟨s,fun _ hw hw' => hausdorff_recovery v.property hw s hw'⟩

lemma support_dual (v : Game P) (i : P) : support (dual v) i = support v i := by
  have f (A : Finset P) (h : i ∉ A) : insert i (univ \ insert i A) = univ \ A := by
    ext j
    by_cases ji : j = i <;> simp [ji,h]
  ext x
  constructor
  · rintro ⟨A,h,rfl⟩
    refine ⟨univ \ insert i A,by simp,?_⟩
    simp only [inc,dual,f A h]
    ring
  · rintro ⟨A,h,rfl⟩
    refine ⟨univ \ insert i A,by simp,?_⟩
    simp only [inc,dual,f A h,Finset.sdiff_sdiff_eq_self (subset_univ _)]
    ring

theorem generic_iff {v : Space P} (h : v ∈ genericSet P)
    {w : Game P} (hw : w ∅ = 0) :
    (∀ i, support v.val i = support w i) ↔ w = v.val ∨ w = dual v.val := by
  constructor
  · intro s
    obtain ⟨_,p,g⟩ := margin h
    apply exact_recovery v.property hw (separated (g 0 p.le) le_rfl)
    exact observed (fun i => by rw [s i,Metric.hausdorffDist_self_zero])
  · rintro (rfl|rfl)
    · exact fun _ => rfl
    · exact fun i => (support_dual v.val i).symm

end Cube

namespace Grouped
open Set
variable {P : Type}

def normalized (P : Type) : Submodule ℝ (Game P) :=
  LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Set P => ℝ) ∅)

abbrev Space (P : Type) := ↥(normalized P)

def splitForm (i : P) : Space P →ₗ[ℝ] ℝ where
  toFun v := d v.val {i}
  map_add' x y := by
    change d (x.val+y.val) {i} = d x.val {i} + d y.val {i}
    simp only [d,Pi.add_apply]
    ring
  map_smul' a x := by
    change d (a • x.val) {i} = a * d x.val {i}
    simp only [d,Pi.smul_apply,smul_eq_mul]
    ring

lemma nonzero [Nontrivial P] (i : P) : splitForm i ≠ 0 := by
  let v : Space P := ⟨fun A => if A = {i} then 1 else 0,
    show (if (∅ : Set P) = {i} then (1:ℝ) else 0) = 0 by simp⟩
  have e : ({i} : Set P)ᶜ ≠ {i} := by
    intro h
    have a : i ∈ ({i} : Set P)ᶜ := h.symm ▸ mem_singleton i
    exact a (mem_singleton _)
  intro eq
  have q : d v.val {i} = 0 := DFunLike.congr_fun eq v
  simp [d,v,e,(singleton_ne_univ i).symm] at q

def regular (i : P) : Set (Space P) := {v | d v.val {i} ≠ 0}

theorem generic [Fintype P] [Nontrivial P] (i : P) :
    IsOpen (regular i) ∧ Dense (regular i) := by
  have h := Cube.open_dense ({splitForm i} : Finset (Space P →ₗ[ℝ] ℝ))
    (by simpa using nonzero i)
  simpa [regular,splitForm] using h

theorem two_games [Nonempty P] {v : Space P} {i : P} (h : v ∈ regular i) :
    v.val ≠ dual v.val ∧ dual v.val ∅ = 0 ∧
      ∀ w : Game P, w ∅ = 0 → (SameLaw v.val w ↔ w = v.val ∨ w = dual v.val) := by
  refine ⟨?_,by simp [dual],fun _ hw => singleton v.property hw i h⟩
  intro eq
  have a := congrFun eq {i}
  unfold dual at a
  apply (show d v.val {i} ≠ 0 from h)
  unfold d
  linarith

#print axioms generic
#print axioms two_games
end Grouped
#print axioms Cube.stable_generic
#print axioms Cube.generic_iff
end Identification
