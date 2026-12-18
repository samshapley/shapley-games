module
public import Shapley.Identification.Groups
public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section
open Set
open scoped Classical
noncomputable section
namespace Identification
variable {P : Type} {v w : Game P}

/-!
# Probabilities of events and actual centered variances

The finite experiment records a vector with one payment per labeled
block. Coordinates outside the partition are zero. A single order is
one point in the sample space even if several orders give the same vector.
-/

def average (v : Game P) (l : Blocks P) (F : Game P → ℝ) :=
  observe v l F / (l.permutations'.length : ℝ)

def probability (v : Game P) (l : Blocks P) (E : Set (Game P)) :=
  average v l (fun x => if x ∈ E then 1 else 0)

def mean (v : Game P) (l : Blocks P) (B : Set P) := average v l (fun x => x B)

def variance (v : Game P) (l : Blocks P) (B : Set P) :=
  average v l (fun x => (x B - mean v l B)^2)

def MeansVariances (v w : Game P) : Prop :=
  ∀ l, Partition l → l.length ≤ 3 → ∀ B ∈ l,
    mean v l B = mean w l B ∧ variance v l B = variance w l B

def Events (v w : Game P) : Prop :=
  ∀ l, Partition l → ∀ E, probability v l E = probability w l E

lemma sample_pos (l : Blocks P) : 0 < (l.permutations'.length : ℝ) := by
  have h : l ∈ l.permutations' := List.mem_permutations'.mpr (List.Perm.refl _)
  exact_mod_cast List.length_pos_of_mem h

lemma average_iff (l : Blocks P) (F : Game P → ℝ) :
    average v l F = average w l F ↔ observe v l F = observe w l F :=
  div_left_inj' (sample_pos l).ne'

private lemma expand_sum (v : Game P) (L : List (Blocks P)) (F : Game P → ℝ)
    (s : Finset (Game P)) (mem : ∀ l ∈ L, payout v l ∈ s) :
    (L.map fun l => F (payout v l)).sum =
      ∑ x ∈ s, F x * (L.map fun l => if payout v l = x then (1:ℝ) else 0).sum := by
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib]
    rw [ih (fun r hr => mem r (List.mem_cons_of_mem _ hr))]
    congr 1
    rw [Finset.sum_eq_single_of_mem (payout v l) (mem l (List.mem_cons_self ..))]
    · simp
    · intro x _ ne
      simp [ne.symm]

/-- Testing indicator functions and testing arbitrary real functions
are equivalent in this finite experiment. -/
theorem events_iff : Events v w ↔ SameLaw v w := by
  constructor
  · intro h l hl F
    let s := (l.permutations'.map (payout v)).toFinset ∪
      (l.permutations'.map (payout w)).toFinset
    have mv : ∀ a ∈ l.permutations', payout v a ∈ s := by
      intro a ha
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem ha))
    have mw : ∀ a ∈ l.permutations', payout w a ∈ s := by
      intro a ha
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem ha))
    unfold observe
    rw [expand_sum v _ F s mv,expand_sum w _ F s mw]
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    have k := (average_iff (v:=v) (w:=w) l
      (fun y => if y ∈ ({x} : Set (Game P)) then 1 else 0)).mp (h l hl {x})
    simpa only [observe,Set.mem_singleton_iff] using k
  · intro h l hl E
    exact (average_iff _ _).mpr (h _ hl _)

private lemma centered {X : Type} (L : List X) (f : X → ℝ) (m : ℝ) :
    (L.map fun x => (f x-m)^2).sum =
      (L.map fun x => (f x)^2).sum - 2*m*(L.map f).sum + L.length*m^2 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih]
    ring

lemma variance_eq (v : Game P) (l : Blocks P) (B : Set P) :
    variance v l B = average v l (fun x => (x B)^2) - (mean v l B)^2 := by
  have hn := (sample_pos l).ne'
  simp only [variance,mean,average,observe]
  rw [centered l.permutations' (fun r => payout v r B)]
  field_simp
  ring

theorem means_variances_iff : MeansVariances v w ↔ SameMoments v w := by
  unfold MeansVariances SameMoments
  have aux (l : Blocks P) (B : Set P) :
      mean v l B = mean w l B ∧ variance v l B = variance w l B ↔
        observe v l (fun x => x B) = observe w l (fun x => x B) ∧
        observe v l (fun x => (x B)^2) = observe w l (fun x => (x B)^2) := by
    rw [variance_eq,variance_eq,←average_iff,←average_iff]
    change (_ ∧ _) ↔ mean v l B = mean w l B ∧ _
    constructor
    · rintro ⟨e,h⟩
      rw [e] at h
      exact ⟨e,sub_left_inj.mp h⟩
    · rintro ⟨e,h⟩
      exact ⟨e,by rw [h,e]⟩
  simp only [aux]

/-- Theorem 1 in terms of probabilities, means and centered variances. -/
theorem statistical [Nonempty P] (hv : v ∅ = 0) (hw : w ∅ = 0) :
    Events v w ↔ MeansVariances v w := by
  rw [events_iff,means_variances_iff,identification hv hw]

#print axioms events_iff
#print axioms variance_eq
#print axioms statistical
end Identification
