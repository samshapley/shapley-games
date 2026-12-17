module
public import Shapley.Uncertainty.Sharp
public import Shapley.Uncertainty.Orders
public import Mathlib.Data.Finset.Option

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Risk

/-! # Attainability by superadditive games

Represent the focal player by none and each other player by some i.
This file transfers the optimal bound from nonnegative profiles to games.
-/

variable {P : Type} [Fintype P] [DecidableEq P]
abbrev Game (P : Type) := OrderRisk.Game (Option P)

def D (v : Game P) (S : Finset P) := v (insertNone S) - v (S.image some)

def realize (f : Finset P → ℝ) (A : Finset (Option P)) : ℝ :=
  (∑ S, f S) * (A.eraseNone.card : ℝ)^2 + if none ∈ A then f A.eraseNone else 0

lemma realizes (f : Finset P → ℝ) : D (realize f) = f := by
  funext S
  simp [D,realize]

lemma real_super {f : Finset P → ℝ} (hn : ∀ S, 0 ≤ f S) (h0 : f ∅ = 0) :
    OrderRisk.superadditive (realize f) := by
  refine ⟨by simp [realize],?_⟩
  intro A B hd
  have h : Disjoint A.eraseNone B.eraseNone :=
    disjoint_left.mpr fun _ a b =>
      disjoint_left.mp hd (mem_eraseNone.mp a) (mem_eraseNone.mp b)
  let M := ∑ S, f S
  have m : 0 ≤ M := sum_nonneg fun s _ => hn s
  have e (s t : Finset P) :
      f s ≤ 2*M*(s.card:ℝ)*t.card + f (s∪t) := by
    by_cases a : s = ∅
    · simpa [a,h0] using hn t
    by_cases b : t = ∅
    · simp [b]
    have x : (1:ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr a)
    have y : (1:ℝ) ≤ t.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr b)
    have mx : M ≤ M*s.card := by simpa using mul_le_mul_of_nonneg_left x m
    have my := mul_le_mul_of_nonneg_left y (show 0 ≤ M*(s.card:ℝ) by positivity)
    have z : f s ≤ M := single_le_sum (fun i _ => hn i) (mem_univ s)
    linarith only [z,m,mx,my,hn (s∪t)]
  simp only [realize,eraseNone_union,card_union_of_disjoint h,Nat.cast_add,mem_union]
  change M * _ + _ + (M * _ + _) ≤ M * _ + _
  by_cases ha : none ∈ A
  · have hb := disjoint_left.mp hd ha
    simp only [ha,hb,true_or,ite_true,ite_false]
    linarith only [e A.eraseNone B.eraseNone]
  · by_cases hb : none ∈ B
    · simp only [ha,hb,or_true,ite_true,ite_false]
      have q := e B.eraseNone A.eraseNone
      rw [union_comm] at q
      linarith only [q]
    · simp only [ha,hb,or_false,ite_false]
      linarith only [show 0 ≤ M*(A.eraseNone.card:ℝ)*B.eraseNone.card by positivity]

namespace Law

variable (L : Law (Finset P))

def GameBound (C : ℝ) : Prop :=
  ∀ v w : Game P, OrderRisk.superadditive v → OrderRisk.superadditive w →
    C * (L.V (D v) + L.V (D w)) ≤ L.V (D (v+w))

lemma valid_excess (hz : L.z = ∅) {v : Game P} (hv : OrderRisk.superadditive v) :
    L.Valid (fun S => D v S - v {none}) := by
  constructor
  · intro S
    have h := hv.2 {none} (S.image some) (by simp)
    have he : {none} ∪ S.image some = insertNone S := by ext (_|x) <;> simp
    rw [he] at h
    unfold D
    linarith
  · have e : insertNone (∅ : Finset P) = {none} := by ext (_|x) <;> simp
    simp [hz,D,e,hv.1]

omit [Fintype P] in
lemma D_add (v w : Game P) : D (v+w) = fun S => D v S + D w S := by
  funext S
  simp only [D,Pi.add_apply]
  ring

lemma game_iff (hz : L.z = ∅) (C : ℝ) : L.GameBound C ↔ L.Bounds C := by
  constructor
  · intro h f g hf hg
    have m := h (realize f) (realize g)
      (real_super hf.1 (hz ▸ hf.2)) (real_super hg.1 (hz ▸ hg.2))
    simpa only [D_add,realizes] using m
  · intro h v w hv hw
    have m := h _ _ (L.valid_excess hz hv) (L.valid_excess hz hw)
    have e (S) : D v S - v {none} + (D w S - w {none}) =
        D (v+w) S - (v {none} + w {none}) := by rw [D_add]; ring
    simpa only [e,Vshift] using m

theorem sharp_games (hz : L.z = ∅) {s : Finset P → Bool} (hs : L.Balanced s) :
    IsGreatest {C | L.GameBound C} (1-L.rho s) := by
  have e : {C | L.GameBound C} = {C | L.Bounds C} := Set.ext fun C => L.game_iff hz C
  rw [e]
  exact L.optimal hs

#print axioms sharp_games
end Law
end Risk
