module
public import Shapley.Identification.Components

@[expose] public section
open Set
open scoped Classical
noncomputable section
namespace Identification

/-!
# Information retained by first moments and by reversal

A probability law on the orders of a fixed partition need only give
equal masses to an order and its reverse for sign changes to remain
invisible. First moments alone recover just the self-dual part.
-/

variable {P : Type} {v w : Game P}

def weighted (v : Game P) (l : Blocks P) (p : Blocks P → ℝ) (F : Game P → ℝ) : ℝ :=
  (l.permutations'.map (fun a => p a * F (payout v a))).sum

def Balanced (l : Blocks P) (p : Blocks P → ℝ) : Prop :=
  ∀ a ∈ l.permutations', p a.reverse = p a

lemma double_weighted (v : Game P) {l : Blocks P} (hl : Partition l)
    {p : Blocks P → ℝ} (hp : Balanced l p) (F : Game P → ℝ) :
    (l.permutations'.map (fun r =>
      p r * F (payout v r) + p r * F (payout v r.reverse))).sum =
      weighted v l p F + weighted v l p F := by
  rw [List.sum_map_add]
  have e := ((reverse_orders hl).map (fun r => p r * F (payout v r))).sum_eq
  simp only [List.map_map,Function.comp_def] at e
  have a : l.permutations'.map (fun r => p r * F (payout v r.reverse)) =
      l.permutations'.map (fun r => p r.reverse * F (payout v r.reverse)) := by
    apply List.map_congr_left
    intro r hr
    rw [hp r hr]
  rw [a,e]
  rfl

/-- The preservation claim even holds for signed reversal-invariant weights. -/
theorem reversal_invariant (h : DataAgree v w) {l : Blocks P} (hl : Partition l)
    {p : Blocks P → ℝ} (hp : Balanced l p) (F : Game P → ℝ) :
    weighted v l p F = weighted w l p F := by
  have eq : l.permutations'.map (fun r =>
      p r * F (payout v r) + p r * F (payout v r.reverse)) =
      l.permutations'.map (fun r =>
      p r * F (payout w r) + p r * F (payout w r.reverse)) := by
    apply List.map_congr_left
    intro r hr
    rw [←mul_add,←mul_add,pair h (hl.perm (List.mem_permutations'.mp hr)) F]
  have e := congrArg List.sum eq
  rw [double_weighted v hl hp F,double_weighted w hl hp F] at e
  linarith

lemma dual_law (v : Game P) : SameLaw v (dual v) := by
  intro l hl F
  have e := ((reverse_orders hl).map (fun a => F (payout v a))).sum_eq
  simp only [List.map_map,Function.comp_def] at e
  unfold observe
  rw [←e]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [reversed v (hl.perm (List.mem_permutations'.mp ha))]

def center (v : Game P) (A : Set P) := (v A + dual v A)/2

def Means (v w : Game P) : Prop :=
  ∀ l, Partition l → ∀ B ∈ l, observe v l (fun x => x B) = observe w l (fun x => x B)

lemma centered_pair (v : Game P) {l : Blocks P} (hl : Partition l) (B : Set P) :
    payout v l B + payout v l.reverse B = 2 * payout (center v) l B := by
  rw [reversed v hl]
  unfold payout center
  ring

lemma same_center (e : center v = center w) : Means v w := by
  intro l hl B _
  have t : l.permutations'.map (fun a => payout v a B + payout v a.reverse B) =
      l.permutations'.map (fun a => payout w a B + payout w a.reverse B) := by
    apply List.map_congr_left
    intro a ha
    have pa := hl.perm (List.mem_permutations'.mp ha)
    rw [centered_pair v pa,centered_pair w pa,e]
  have he := congrArg List.sum t
  rw [double_obs v hl (fun y => y B),double_obs w hl (fun y => y B)] at he
  linarith

theorem means_iff [Nonempty P] (hv : v ∅ = 0) (hw : w ∅ = 0) :
    Means v w ↔ center v = center w := by
  refine ⟨?_,same_center⟩
  intro h
  have e := h _ one univ (by simp)
  have total : v univ = w univ := by
    simpa [observe,payout,prior,List.permutations',List.permutations'Aux,hv,hw] using e
  funext S
  by_cases s : S = ∅
  · simp [center,dual,s,hv,hw]
  by_cases t : S = univ
  · simp [center,dual,t,hv,hw,total]
  have z := h _ (two s t) S (by simp)
  have ne : S ≠ Sᶜ := by
    intro eq
    apply s
    exact disjoint_self.mp (show Disjoint S S by
      nth_rw 2 [eq]; exact Set.disjoint_left.mpr (fun _ x y => y x))
  simp [observe,payout,prior,List.permutations',List.permutations'Aux,ne,hv,hw] at z
  unfold center dual
  linarith

/-- An active singleton serves as an anchor for every other split. -/
theorem singleton [Nonempty P] (hv : v ∅ = 0) (hw : w ∅ = 0) (i : P)
    (nz : d v {i} ≠ 0) : SameLaw v w ↔ w = v ∨ w = dual v := by
  constructor
  · intro law
    have a := (classification hv hw).mp law
    have linked (S : Set P) :
        d v {i} * d v S = d w {i} * d w S := by
      by_cases m : i ∈ S
      · exact a.prod _ _ (singleton_subset_iff.mpr m)
      · rw [←dc v S,←dc w S]
        exact a.prod _ _ (singleton_subset_iff.mpr m)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (square_d a {i}) with e|e
    · left
      funext S
      have eq := linked S
      rw [←e] at eq
      exact ((equal_d a S).mpr (mul_left_cancel₀ nz eq)).symm
    · right
      funext S
      have eq := linked S
      rw [show d w {i} = -d v {i} by linarith,neg_mul,←mul_neg] at eq
      have de := mul_left_cancel₀ nz eq
      unfold d at de
      unfold dual
      linarith [a.total,a.diff S]
  · rintro (rfl|rfl)
    · exact fun _ _ _ => rfl
    · exact dual_law _

theorem no_residual [Nonempty P] (hv : v ∅ = 0) (hw : w ∅ = 0)
    (zero : ∀ S, d v S = 0) (h : SameLaw v w) : v = w := by
  have a := (classification hv hw).mp h
  funext S
  apply (equal_d a S).mpr
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (square_d a S) with e|e <;> linarith [zero S]

theorem superadditive_unique [Nonempty P] (hv : v ∅ = 0) (hw : w ∅ = 0)
    (h : SameLaw v w)
    (a : ∀ A B, Disjoint A B → v A + v B ≤ v (A ∪ B))
    (b : ∀ A B, Disjoint A B → w A + w B ≤ w (A ∪ B)) : v = w := by
  exact sign_unique hv hw h
    (fun S => by simpa using a S Sᶜ disjoint_compl_right)
    (fun S => by simpa using b S Sᶜ disjoint_compl_right)

#print axioms reversal_invariant
#print axioms means_iff
#print axioms singleton
#print axioms superadditive_unique
end Identification
