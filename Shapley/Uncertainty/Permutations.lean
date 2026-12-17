module
public import Shapley.Uncertainty.Association
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Logic.Equiv.Option
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Risk.Balance
variable {P : Type} [Fintype P] [DecidableEq P]

/-!
# From a random permutation to the predecessor formula

Take none as the focal player. Its rank is uniform by symmetry, and
the permutations of the other labels act transitively on each level.
These facts transfer both the optimum and the convex case to the
permutation definition of uncertainty.
-/

abbrev Draw (P : Type) [Fintype P] := OrderRisk.Order (Option P)
abbrev Rank (P : Type) [Fintype P] := Fin (Fintype.card (Option P))

def predSet (π : Draw P) := univ.filter (fun i => π (some i) < π none)

lemma image_some (π : Draw P) : (predSet π).image some = OrderRisk.before none π := by
  ext (_|i) <;> simp [predSet,OrderRisk.before]

lemma size_pred (π : Draw P) : (predSet π).card = (π none).val := by
  have e : (OrderRisk.before none π).image π = Iio (π none) := by
    ext k
    simp [OrderRisk.before,←Equiv.eq_symm_apply]
  rw [←card_image_of_injective _ (Option.some_injective P),image_some,
    ←card_image_of_injective _ π.injective,e,Fin.card_Iio]

lemma value (v : Game P) (π : Draw P) :
    OrderRisk.marginal v none π = D v (predSet π) := by
  have h : insertNone (predSet π) = insert none ((predSet π).image some) := by
    ext (_|i) <;> simp
  simp only [OrderRisk.marginal,D,h,image_some]

lemma rank_probability (k : Rank P) :
    (𝔼 π : Draw P, if π none = k then (1:ℝ) else 0) = 1 / ((Fintype.card P : ℝ)+1) := by
  let z : Rank P := ⟨0,by simp⟩
  have e (π : Draw P) : (Equiv.swap k z (π none)).val = 0 ↔ π none = k := by
    rw [show ∀ a : Rank P, a.val = 0 ↔ a = z from
      fun a => ⟨fun h => Fin.ext h,fun h => by rw [h]⟩]
    rw [Equiv.swap_apply_eq_iff,Equiv.swap_apply_right]
  have eq : (𝔼 π : Draw P, if π none = k then (1:ℝ) else 0) =
      𝔼 π : Draw P, OrderRisk.first none π := by
    apply Fintype.expect_equiv ((Equiv.refl _).equivCongr (Equiv.swap k z))
    intro π
    simp [OrderRisk.first,e]
  rw [eq,OrderRisk.first_mean,Fintype.card_option,Nat.cast_add,Nat.cast_one]

def atom (A : Finset P) (π : Draw P) : ℝ := if predSet π = A then 1 else 0

lemma uniform_level {A B : Finset P} (eq : A.card = B.card) :
    (𝔼 π, atom A π) = 𝔼 π, atom B π := by
  obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq A B eq
  apply Fintype.expect_equiv (e.optionCongr.equivCongr (Equiv.refl _))
  intro π
  have aux : predSet ((e.optionCongr.equivCongr (Equiv.refl _)) π) =
      (predSet π).map e.toEmbedding := by
    ext i
    simp [predSet,Equiv.optionCongr]
    exact (mem_filter.trans (and_iff_right (mem_univ _)))
  simp [atom,aux,←he]

lemma pred_probability (A : Finset P) :
    (𝔼 π, atom A π) = 1 / (((Fintype.card P : ℝ) + 1) * (Fintype.card P).choose A.card) := by
  let k : Rank P := ⟨A.card,by rw [Fintype.card_option]; exact Nat.lt_succ_of_le (card_le_univ _)⟩
  let L := (univ : Finset P).powersetCard A.card
  have eq (π : Draw P) : (∑ S ∈ L, atom S π) = if π none = k then 1 else 0 := by
    simp [atom,L,mem_powersetCard,size_pred,k,Fin.ext_iff]
  have cardL : L.card = (Fintype.card P).choose A.card := by simp [L]
  have e : ((Fintype.card P).choose A.card : ℝ) * (𝔼 π, atom A π) =
      1 / ((Fintype.card P:ℝ)+1) := by
    calc
      _ = ∑ _ ∈ L, 𝔼 π, atom A π := by rw [sum_const,cardL,nsmul_eq_mul]
      _ = ∑ S ∈ L, 𝔼 π, atom S π := sum_congr rfl fun S hS =>
        uniform_level (mem_powersetCard.mp hS).2.symm
      _ = 𝔼 π : Draw P, ∑ S ∈ L, atom S π := (expect_sum_comm _ _ (fun π S => atom S π)).symm
      _ = _ := by simp only [eq,rank_probability]
  rw [←div_div,←e]
  exact (mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.choose_pos (card_le_univ A)).ne')).symm

variable (hp : 0 < Fintype.card P)

theorem expectation (f : Finset P → ℝ) :
    (𝔼 π : Draw P, f (predSet π)) = (measure P hp).E f := by
  calc
    _ = 𝔼 π : Draw P, ∑ S : Finset P, atom S π * f S := by
      simp [atom,ite_mul]
    _ = ∑ S : Finset P, 𝔼 π : Draw P, atom S π * f S :=
      expect_sum_comm _ _ (fun π S => atom S π * f S)
    _ = _ := by simp only [←expect_mul,pred_probability,Law.E,mass]

theorem variance (v : Game P) :
    OrderRisk.uncertainty v none = (measure P hp).V (D v) := by
  unfold OrderRisk.uncertainty
  rw [OrderRisk.moments]
  simp only [value,expectation hp (D v),expectation hp (fun S => (D v S)^2),Law.V]

def Bound (P : Type) [Fintype P] [DecidableEq P] (C : ℝ) : Prop :=
  ∀ v w : Game P, OrderRisk.superadditive v → OrderRisk.superadditive w →
    C * (OrderRisk.uncertainty v none + OrderRisk.uncertainty w none) ≤
      OrderRisk.uncertainty (v+w) none

include hp in
/-- This coefficient is optimal over games, now directly for random permutations. -/
theorem sharp_orders :
    IsGreatest {C | Bound P C} (coefficient (Fintype.card P)) := by
  have eq : {C | Bound P C} = {C | (measure P hp).GameBound C} := by
    ext C
    simp only [Set.mem_ofPred,Bound,Law.GameBound,variance hp]
  rw [eq]
  exact sharp_shapley hp

def ConvexGame (v : Game P) : Prop :=
  ∀ A B, v A + v B ≤ v (A ∩ B) + v (A ∪ B)

omit [Fintype P] in
lemma monotone_D {v : Game P} (h : ConvexGame v) : Monotone (D v) := by
  intro S T sub
  have e : insertNone S ∩ T.image some = S.image some := by
    ext (_|i)
    · simp
    · simp; exact fun hi => sub hi
  have g : insertNone S ∪ T.image some = insertNone T := by
    ext (_|i)
    · simp
    · simp; exact fun hi => sub hi
  have hs := h (insertNone S) (T.image some)
  rw [e,g] at hs
  unfold D
  linarith

include hp in
theorem convex_orders {v w : Game P} (hv : ConvexGame v) (hw : ConvexGame w) :
    OrderRisk.uncertainty v none + OrderRisk.uncertainty w none ≤
      OrderRisk.uncertainty (v+w) none := by
  rw [variance hp,variance hp,variance hp,Law.D_add]
  exact increasing hp _ _ (monotone_D hv) (monotone_D hw)

#print axioms expectation
#print axioms sharp_orders
#print axioms convex_orders
end Risk.Balance
