module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! The variance bound in Kargin's 2003 Conjecture 4.1.
T is the finite set of other players, i is the focal player.
We center every marginal by the player's singleton payoff.
The contribution of the empty predecessor set then vanishes.
Each remaining size has mass 1/n, with uniform probability within size.
-/
noncomputable section
open Finset
namespace MarginalRisk
variable {ι : Type}
abbrev Game (ι : Type) := Finset ι → ℝ
def Super [DecidableEq ι] (v : Game ι) : Prop :=
  v ∅ = 0 ∧ ∀ A B, Disjoint A B → v A + v B ≤ v (A ∪ B)
def excess [DecidableEq ι] (v : Game ι) (i : ι) (S : Finset ι) := v (insert i S) - v S - v {i}

/-- The sum of conditional means over positive predecessor sizes. -/
def total (T : Finset ι) (f : Game ι) : ℝ :=
  ∑ k ∈ range T.card, (∑ S ∈ T.powersetCard (k+1), f S) /
    (T.card.choose (k+1) : ℝ)

variable (T : Finset ι)

lemma total_const (c : ℝ) : total T (fun _ => c) = T.card * c := by
  unfold total
  calc
    _ = ∑ _k ∈ range T.card, c := by
      refine sum_congr rfl ?_
      intro k hk
      have pos : (0 : ℝ) < T.card.choose (k+1) := by
        exact_mod_cast Nat.choose_pos (Nat.succ_le_of_lt (mem_range.mp hk))
      rw [sum_const,card_powersetCard,nsmul_eq_mul]
      field_simp
    _ = _ := by simp

lemma total_pos {f : Game ι} (hf : ∀ S, S ⊆ T → 0 ≤ f S) :
    0 ≤ total T f := by
  apply sum_nonneg
  intro k _
  exact div_nonneg (sum_nonneg fun S hS => hf S (mem_powersetCard.mp hS).1) (by positivity)

lemma total_add (f g : Game ι) :
    total T (fun S => f S + g S) = total T f + total T g := by
  simp only [total,sum_add_distrib,add_div]

lemma total_scale (a : ℝ) (f : Game ι) :
    total T (fun S => a * f S) = a * total T f := by
  simp only [total,← Finset.mul_sum,mul_div_assoc]

lemma cs (f : Game ι) :
    (total T f)^2 ≤ T.card * total T (fun S => (f S)^2) := by
  by_cases ht : T.card = 0
  · simp [total,ht]
  have pos : (0 : ℝ) < T.card := by exact_mod_cast Nat.pos_of_ne_zero ht
  let m : ℝ := T.card
  let a := total T f
  have sq : 0 ≤ total T (fun S => m^2 * (f S)^2 + (-(2*m*a)) * f S + a^2) := by
    apply total_pos
    intro S _
    linarith only [sq_nonneg (m * f S - a)]
  rw [total_add,total_add,total_scale,total_scale,total_const] at sq
  unfold m a at sq
  apply le_of_mul_le_mul_left _ pos
  linarith

def scaled (f : Game ι) : ℝ :=
  (T.card + (1 : ℝ))*total T (fun S => (f S)^2) - (total T f)^2

def variance [DecidableEq ι] (i : ι) (v : Game ι) : ℝ :=
  scaled T (excess v i) / (T.card + (1 : ℝ))^2

lemma identity (f g : Game ι) :
    ((T.card : ℝ)+2) * scaled T (fun S => f S + g S) -
      2 * (scaled T f + scaled T g) =
    ((T.card : ℝ)+1) * (T.card * total T (fun S => (f S + g S)^2) -
      (total T (fun S => f S + g S))^2) +
    4 * (T.card + (1 : ℝ)) * total T (fun S => f S*g S) +
    (total T f - total T g)^2 := by
  have he : (fun S => (f S + g S)^2) =
      fun S => (f S)^2 + (g S)^2 + 2*(f S*g S) := by funext S; ring
  unfold scaled
  simp only [he,total_add,total_scale]
  ring

variable [DecidableEq ι]

lemma excess_pos {v : Game ι} {i : ι} (hi : i ∉ T) (hv : Super v)
    {S : Finset ι} (hS : S ⊆ T) : 0 ≤ excess v i S := by
  have h := hv.2 {i} S (disjoint_singleton_left.mpr (fun h => hi (hS h)))
  rw [singleton_union] at h
  unfold excess
  linarith

/-- n = T.card + 1. Kargin's bound with variance coefficient 2/(n+1). -/
theorem kargin {i : ι} (hi : i ∉ T) {v w : Game ι} (hv : Super v) (hw : Super w) :
    (2 / ((T.card : ℝ)+2)) * (variance T i v + variance T i w) ≤
      variance T i (fun S => v S + w S) := by
  let f := excess v i
  let g := excess w i
  have he : excess (fun S => v S + w S) i = fun S => f S + g S := by
    funext S
    unfold f g excess
    ring
  have hfg : 0 ≤ total T (fun S => f S * g S) :=
    total_pos T fun S hS => mul_nonneg (excess_pos T hi hv hS) (excess_pos T hi hw hS)
  have e := identity T f g
  have h := sub_nonneg.mpr (cs T (fun S => f S + g S))
  have h1 := mul_nonneg (show (0 : ℝ) ≤ T.card + 1 by positivity) h
  have h2 := mul_nonneg (show (0 : ℝ) ≤ 4 * (T.card + (1 : ℝ)) by positivity) hfg
  have key : 2*(scaled T f + scaled T g) ≤ ((T.card : ℝ)+2)*scaled T (fun S => f S + g S) :=
    by linarith only [e,h1,h2,sq_nonneg (total T f - total T g)]
  unfold variance
  rw [he, ← add_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ ((T.card : ℝ)+2)]
  exact key

#print axioms identity
#print axioms kargin
end MarginalRisk
