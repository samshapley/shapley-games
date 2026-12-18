module
public import Shapley.Identification.Queries
public import Shapley.Identification.Moments

@[expose] public section
open Set
open scoped Classical
noncomputable section
namespace Identification

/-!
# The data before and after querying

The grand total comes from either a single two-block experiment or the
one-block experiment. The sign of one actual residual per component
selects a unique game within an observational class.
-/

variable {P : Type} {v w : Game P}

def TwoData (v w : Game P) : Prop :=
  ∀ S, S ≠ ∅ → S ≠ univ →
    mean v [S,Sᶜ] S = mean w [S,Sᶜ] S ∧ variance v [S,Sᶜ] S = variance w [S,Sᶜ] S

lemma split_stats (v : Game P) (hv : v ∅ = 0) {S : Set P} (a : S ≠ ∅) :
    mean v [S,Sᶜ] S = (v S + v univ - v Sᶜ)/2 ∧
    variance v [S,Sᶜ] S = (d v S)^2/4 := by
  have ne : S ≠ Sᶜ := by
    intro e
    exact a (disjoint_self.mp (show Disjoint S S by
      nth_rw 2 [e]; exact Set.disjoint_left.mpr (fun _ x y => y x)))
  rw [variance_eq]
  simp [mean,average,observe,payout,prior,ne,hv,List.permutations',
    List.permutations'Aux,d]
  constructor <;> ring

lemma Base.two_data (h : Base v w) (hv : v ∅ = 0) (hw : w ∅ = 0) :
    TwoData v w := by
  intro A ha _
  rw [(split_stats v hv ha).1,(split_stats w hw ha).1,
      (split_stats v hv ha).2,(split_stats w hw ha).2,h.sq]
  constructor
  · linarith [h.diff A,h.total]
  · rfl

lemma two_base (hv : v ∅ = 0) (hw : w ∅ = 0) (total : v univ = w univ)
    (t : TwoData v w) : Base v w := by
  refine ⟨total,?_,?_⟩
  · intro S
    by_cases a : S = ∅
    · simp [a,hv,hw,total]
    by_cases b : S = univ
    · simp [b,hv,hw,total]
    have m := (t S a b).1
    rw [(split_stats v hv a).1,(split_stats w hw a).1] at m
    linarith
  · intro S
    by_cases a : S = ∅
    · simp [d,a,hv,hw]
    by_cases b : S = univ
    · simp [d,b,hv,hw]
    have m := (t S a b).2
    rw [(split_stats v hv a).2,(split_stats w hw a).2] at m
    linarith

theorem two_iff [Nontrivial P] (hv : v ∅ = 0) (hw : w ∅ = 0) :
    TwoData v w ↔ Base v w := by
  refine ⟨?_,fun b => b.two_data hv hw⟩
  intro t
  obtain ⟨i,j,ne⟩ := exists_pair_ne P
  let S : Set P := {i}
  have a : S ≠ ∅ := Set.singleton_ne_empty _
  have b : S ≠ univ := by
    intro g
    have hj : j ∈ S := g.symm ▸ Set.mem_univ _
    exact ne (Eq.symm hj)
  have c : Sᶜ ≠ ∅ := by simpa using b
  have d : Sᶜ ≠ univ := by simpa using a
  have x := (t S a b).1
  have y := (t Sᶜ c d).1
  rw [(split_stats v hv a).1,(split_stats w hw a).1] at x
  rw [(split_stats v hv c).1,(split_stats w hw c).1,compl_compl] at y
  exact two_base hv hw (by linarith) t

/-- One fixed question per component, with no choice depending on the
unknown game. Representatives are taken from the reference game. -/
def signsOf (u : Fiber v) : Color v :=
  fun c => decide (0 < d u.val c.out.val)

theorem signs_determine [Nonempty P] (hv : v ∅ = 0) :
    Function.Injective (signsOf (v:=v)) := by
  intro u w e
  have a := (classification hv u.property.1).mp u.property.2
  have b := (classification hv w.property.1).mp w.property.2
  have o : orient a = orient b := by
    funext c
    let S := c.out.val
    have eq : (0 < d u.val S) ↔ (0 < d w.val S) := by
      have z := congrFun e c
      simpa only [signsOf,decide_eq_decide,S] using z
    have sd : d u.val S = d w.val S := by
      have q := (square_d a S).symm.trans (square_d b S)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with q|q
      · exact q
      by_cases pos : 0 < d u.val S
      · linarith [eq.mp pos]
      · have other := mt eq.mpr pos
        linarith
    have diff : u.val S = w.val S := by
      unfold d at sd
      linarith [a.diff S,b.diff S,a.total,b.total]
    have r : orient a (Quot.mk (edge v) c.out) = orient b (Quot.mk (edge v) c.out) := by
      change decide (v S ≠ u.val S) = decide (v S ≠ w.val S)
      simp only [diff]
    simpa only [Quot.out_eq] using r
  exact Subtype.ext ((recover a).symm.trans ((congrArg twist o).trans (recover b)))

#print axioms two_iff
#print axioms signs_determine
end Identification
