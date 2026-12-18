module
public import Shapley.Bonus.Orders
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Bonus.Sharpness
variable {P : Type} [Fintype P] [DecidableEq P]

/-!
# Separated pairs of quota games

The derivative in a fixed player is 1 at exactly one level. Inverting on
the smaller Boolean lattice identifies the magnitude of each dividend.
-/

omit [Fintype P] in
lemma alternating (D U : Finset P) :
    (∑ S ∈ D.powerset, if U ⊆ S then (-1:ℝ)^S.card else 0) =
      if U = D then (-1:ℝ)^D.card else 0 := by
  by_cases eq : U = D
  · subst U
    rw [sum_eq_single D]
    · simp
    · intro S hS ne
      have h : ¬D ⊆ S := fun e => ne (Subset.antisymm (mem_powerset.mp hS) e)
      exact ite_eq_right h
    · simp
  rw [ite_eq_right eq]
  by_cases sub : U ⊆ D
  · obtain ⟨j,hj,hs⟩ := ssubset_iff_exists_subset_erase.mp
      (show U ⊂ D from ⟨sub,fun h => eq (Subset.antisymm sub h)⟩)
    have hju := (subset_erase.mp hs).2
    have hD : D = insert j (D.erase j) := (insert_erase hj).symm
    conv_lhs =>
      arg 1
      rw [hD]
    rw [sum_powerset_insert (notMem_erase _ _),←sum_add_distrib]
    apply sum_eq_zero
    intro S hS
    have hn : j ∉ S := fun a => notMem_erase j D ((mem_powerset.mp hS) a)
    simp only [card_insert_of_notMem hn,subset_insert_iff_of_notMem hju,pow_succ]
    split <;> ring
  · apply sum_eq_zero
    intro S hS
    exact ite_eq_right (fun h => sub (Subset.trans h (mem_powerset.mp hS)))

lemma derivative (v : Plan P) (i : P) (S : Finset P) (hi : i ∉ S) :
    worth v (insert i S) - worth v S =
      ∑ T : Team P, if i ∈ T.val ∧ T.val.erase i ⊆ S then v T else 0 := by
  unfold worth
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  by_cases h : i ∈ T.val
  · have n : ¬T.val ⊆ S := fun e => hi (e h)
    simp [subset_insert_iff,h,n]
  · simp [subset_insert_iff_of_notMem h,h]

lemma invert (v : Plan P) (T : Team P) (i : P) (hi : i ∈ T.val) :
    let D := T.val.erase i
    (∑ S ∈ D.powerset, (-1:ℝ)^S.card * (worth v (insert i S) - worth v S)) =
      (-1:ℝ)^D.card * v T := by
  let D := T.val.erase i
  calc
    _ = ∑ S ∈ D.powerset, ∑ U : Team P,
        if i ∈ U.val then (if U.val.erase i ⊆ S then (-1:ℝ)^S.card else 0)*v U else 0 := by
      apply sum_congr rfl
      intro S hs
      have hn : i ∉ S := fun h => notMem_erase i T.val ((mem_powerset.mp hs) h)
      rw [derivative v _ _ hn,Finset.mul_sum]
      apply sum_congr rfl
      intro U _
      by_cases p : i ∈ U.val <;> by_cases q : U.val.erase i ⊆ S <;> simp [p,q]
    _ = _ := by
      rw [sum_comm,sum_eq_single T]
      · simp only [hi,ite_true,←sum_mul,alternating,D]
      · intro U _ ne
        by_cases h : i ∈ U.val
        · have no : U.val.erase i ≠ D := by
            intro eq
            apply ne
            apply Subtype.ext
            rw [←insert_erase h,eq]
            exact insert_erase hi
          simp only [h,ite_true,←sum_mul,alternating,ite_eq_right no,zero_mul]
        · simp [h]
      · simp

lemma signed_coefficient (k : Rank P) (T : Team P) :
    (-1 : ℝ) ^ (T.val.card - 1) * quota k T =
      ((T.val.card - 1).choose k.val : ℝ) * (-1) ^ k.val := by
  obtain ⟨i,hi⟩ := T.property
  let D := T.val.erase i
  have e : (-1:ℝ)^D.card * quota k T = (D.card.choose k.val:ℝ)*(-1:ℝ)^k.val := by
    calc
      _ = ∑ S ∈ D.powerset, (-1:ℝ)^S.card * (worth (quota k) (insert i S)-worth (quota k) S) :=
        (invert (quota k) T i hi).symm
      _ = ∑ S ∈ D.powersetCard k.val, (-1:ℝ)^k.val := by
        rw [powersetCard_eq_filter, sum_filter]
        apply sum_congr rfl
        intro S hs
        have hn : i ∉ S := fun h => notMem_erase i T.val ((mem_powerset.mp hs) h)
        rw [worth_quota,worth_quota,card_insert_of_notMem hn]
        rcases lt_trichotomy k.val S.card with h|h|h
        · simp [h,h.le,h.ne']
        · rw [h]; simp
        · simp [h.ne,h.not_ge,h.not_gt]
      _ = _ := by rw [sum_const,card_powersetCard,nsmul_eq_mul]
  simpa only [D,card_erase_of_mem hi] using e

lemma coefficient (k : Rank P) (T : Team P) :
    |quota k T| = ((T.val.card - 1).choose k.val : ℝ) := by
  simpa [abs_mul,abs_pow] using congrArg abs (signed_coefficient k T)

lemma strictly {m a b : ℕ} (h : a < b) (hb : 2*b ≤ m) :
    m.choose a < m.choose b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have next : m.choose b < m.choose (b+1) := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le (b+1))
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with e|rfl
    · exact (ih e (by omega)).trans next
    · exact next

/-- The number of unequal dividend coordinates. -/
def dist (v w : Plan P) : ℕ := (univ.filter (fun T => v T ≠ w T)).card

omit [DecidableEq P] in
lemma dist_symm (v w : Plan P) : dist v w = dist w v := by
  unfold dist
  congr 1
  ext T
  simp [ne_comm]

omit [DecidableEq P] in
@[simp] lemma dist_refl (v : Plan P) : dist v v = 0 := by simp [dist]

lemma triangle (u v w : Plan P) : dist u w ≤ dist u v + dist v w := by
  unfold dist
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro T h
  simp only [mem_filter,mem_union,mem_univ,true_and] at h ⊢
  exact or_iff_not_imp_left.mpr fun a b => h ((not_not.mp a).trans b)

lemma unit_step (v : Plan P) (T : Team P) (d : ℝ) :
    dist v (v + Pi.single T d) ≤ 1 := by
  unfold dist
  apply le_trans _ (card_singleton T).le
  apply card_le_card
  intro U h
  by_contra no
  have ne := mt mem_singleton.mpr no
  exact (mem_filter.mp h).2 (by simp [Pi.single_eq_of_ne ne])

abbrev Slot (P : Type) [Fintype P] := Fin (Fintype.card P / 8)

def radius (P : Type) [Fintype P] : ℕ := 2 ^ (Fintype.card P - 3)

/-- Pair j has zero-based quota indices 2j and 2j+1. -/
def index (j : Slot P) (b : Bool) : Rank P := ⟨2*j.val + (if b then 1 else 0), by
  have := j.isLt
  split <;> omega⟩

lemma far_of_large (h : 8 ≤ Fintype.card P) {v w : Plan P}
    (hd : ∀ T, Fintype.card P ≤ 2*T.val.card → v T ≠ w T) :
    2 * radius P + 1 < dist v w := by
  let A := univ.filter fun T : Team P => v T ≠ w T
  let H := A.image Subtype.val
  have big (S : Finset P) (hs : Fintype.card P ≤ 2*S.card) : S ∈ H := by
    let T : Team P := ⟨S,card_pos.mp (by omega)⟩
    exact mem_image.mpr ⟨T,mem_filter.mpr ⟨mem_univ _,hd T hs⟩,rfl⟩
  have cover : (univ : Finset (Finset P)) ⊆ H ∪ H.image (fun S => Sᶜ) := by
    intro S _
    by_cases hs : Fintype.card P ≤ 2*S.card
    · exact mem_union_left _ (big S hs)
    · have hs' : Fintype.card P ≤ 2*Sᶜ.card := by rw [card_compl]; omega
      exact mem_union_right _ (mem_image.mpr ⟨Sᶜ,big Sᶜ hs',compl_compl _⟩)
  have count := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le (s:=A) (f:=Subtype.val)) (card_image_le.trans
      (card_image_le (s:=A) (f:=Subtype.val)))))
  rw [card_univ,Fintype.card_finset] at count
  have large : 2 ^ Fintype.card P = 8 * radius P := by
    unfold radius
    conv_lhs => rw [show Fintype.card P = 3+(Fintype.card P-3) by omega,pow_add]
    norm_num
  have pos : 0 < radius P := Nat.pow_pos (by decide)
  change 2*radius P+1 < A.card
  omega

lemma pairs_far (h : 8 ≤ Fintype.card P) {j k : Slot P} (ne : j ≠ k) (a b : Bool) :
    2 * radius P + 1 < dist (quota (index j a)) (quota (index k b)) := by
  apply far_of_large h
  intro T hT e
  have coeff := congrArg abs e
  rw [coefficient,coefficient] at coeff
  have eq := Nat.cast_injective (R:=ℝ) coeff
  have hj := j.isLt
  have hk := k.isLt
  have hne : (index j a).val ≠ (index k b).val := by
    have : j.val ≠ k.val := mt Fin.ext ne
    simp only [index]
    split_ifs <;> omega
  rcases lt_or_gt_of_ne hne with lt|gt
  · exact (strictly (m:=T.val.card-1) lt (by simp only [index]; split <;> omega)).ne eq
  · exact (strictly (m:=T.val.card-1) gt (by simp only [index]; split <;> omega)).ne eq.symm

def depth (v : Plan P) (j : Slot P) :=
  min (dist v (quota (index j false))) (dist v (quota (index j true)))

lemma nearest (v : Plan P) (j : Slot P) :
    ∃ b, depth v j = dist v (quota (index j b)) := by
  unfold depth
  rcases le_total (dist v (quota (index j false))) (dist v (quota (index j true))) with h|h
  · exact ⟨false,min_eq_left h⟩
  · exact ⟨true,min_eq_right h⟩

lemma depth_le (v : Plan P) (j : Slot P) (b : Bool) :
    depth v j ≤ dist v (quota (index j b)) := by
  cases b
  · exact min_le_left _ _
  · exact min_le_right _ _

lemma depths (v w : Plan P) (j : Slot P) :
    depth v j ≤ dist v w + depth w j := by
  obtain ⟨b,e⟩ := nearest w j
  rw [e]
  exact (depth_le v j b).trans (triangle _ _ _)

lemma centers (h : 8 ≤ Fintype.card P) (v w : Plan P) {j k : Slot P} (ne : j ≠ k) :
    2 * radius P + 1 < depth v j + dist v w + depth w k := by
  obtain ⟨a,ea⟩ := nearest v j
  obtain ⟨b,eb⟩ := nearest w k
  rw [ea,eb,dist_symm v (quota _)]
  exact lt_of_lt_of_le (pairs_far h ne a b)
    ((triangle _ w _).trans (Nat.add_le_add_right (triangle _ v w) _))

/-- Draw a slot and a threshold. The same draw is used at both games. -/
abbrev Ticket (P : Type) [Fintype P] := Slot P × Fin (radius P)

def active (v : Plan P) (x : Ticket P) : Prop := x.2.val < depth v x.1

lemma threshold {v w : Plan P} (step : dist v w ≤ 1) {x : Ticket P}
    (diff : ¬(active v x ↔ active w x)) :
    depth v x.1 ≤ radius P ∧ x.2.val = min (depth v x.1) (depth w x.1) := by
  have a := depths v w x.1
  have b := depths w v x.1
  rw [dist_symm w v] at b
  have hx := x.2.isLt
  unfold active at diff
  omega

/-- Only one ticket can change state across a one-dividend step. -/
theorem one_change (h : 8 ≤ Fintype.card P) {v w : Plan P} (step : dist v w ≤ 1)
    {x y : Ticket P} (hx : ¬(active v x ↔ active w x)) (hy : ¬(active v y ↔ active w y)) :
    x = y := by
  obtain ⟨a,b⟩ := threshold step hx
  obtain ⟨c,d⟩ := threshold step hy
  have eq : x.1 = y.1 := by
    by_contra ne
    have := centers h v v ne
    rw [dist_refl] at this
    omega
  rw [eq] at b
  exact Prod.ext eq (Fin.ext (b.trans d.symm))

/-- A code separating the paths to the quotas must differ from each
quota on every nonsingleton coordinate. -/
lemma code_ne {z v : Plan P} (c : Code z v) (T : Team P) (ht : 1 < T.val.card) :
    z T ≠ v T := by
  intro e
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp ht
  let g : Selector P := Classical.arbitrary _
  let σ := Function.update g T (⟨i,hi⟩ : ↥T.val)
  let τ := Function.update g T (⟨j,hj⟩ : ↥T.val)
  have a : award (v-z) τ = award (v-z) σ := by
    apply sum_congr rfl
    intro U _
    by_cases he : U = T
    · subst U; simp [e]
    · simp [σ,τ,Function.update_of_ne he]
  have same := c σ τ σ (by rw [a,award_sub,add_sub_cancel])
  have eq := congrArg (fun s : Selector P => (s T).val) same
  exact ne (by simpa [σ,τ] using eq)

theorem all_active (h : 8 ≤ Fintype.card P) :
    ∃ z : Plan P, Function.Injective (award z) ∧ ∀ x : Ticket P, active z x := by
  obtain ⟨z,hz⟩ := separating (univ.image (quota (P:=P)))
  have code (k : Rank P) : Code z (quota k) := hz _ (mem_image_of_mem _ (mem_univ k))
  refine ⟨z,(code ⟨0,by omega⟩).injective,?_⟩
  intro x
  obtain ⟨b,e⟩ := nearest z x.1
  have d := far_of_large h (v:=z) (w:=quota (index x.1 b))
    (fun T ht => code_ne (code _) T (by omega))
  have ht := x.2.isLt
  unfold active
  omega

#print axioms one_change
#print axioms all_active
end Bonus.Sharpness
