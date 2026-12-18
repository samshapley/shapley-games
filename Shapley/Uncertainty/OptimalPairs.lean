module
public import Shapley.Uncertainty.Rigidity
public import Shapley.Uncertainty.Families

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Risk.Law

/-!
# All attaining pairs, including laws with zero-mass outcomes

The two excess marginals are scalar multiples of complementary
indicators on a closest split. Their variances agree except when
the law has a single positive-mass outcome outside the zero event.
This describes equality for the sharp coefficient, which may differ
from the simpler universal lower bound.
-/

variable {Ω : Type} [Fintype Ω] {L : Law Ω} {s t : Ω → Bool} {f g : Ω → ℝ}

lemma flat_product (hs : L.Balanced s) (ht : L.Balanced t)
    (a : L.Flat t f) (b : L.Flat (flip t) g) :
    (L.E f * L.E g)^2 = L.rho s ^ 2 * (L.V f * L.V g) := by
  obtain ⟨u,hu,vu⟩ := a.moments
  obtain ⟨v,hv,vv⟩ := b.moments
  change L.E g = v * L.b t at hv
  change L.V g = v^2 * (L.b t * (1-L.b t)) at vv
  rw [hu,hv,vu,vv]
  linear_combination u^2*v^2*L.a t*L.b t * ((balance_eq hs).mp ht)

lemma sufficient_shape (hs : L.Balanced s) (hf : L.Valid f) (hg : L.Valid g)
    (ht : L.Balanced t) (a : L.Flat t f) (b : L.Flat (flip t) g)
    (casesEq : L.rho s = 0 ∨ L.V f = L.V g) : L.Tight s f g := by
  have p := flat_product hs ht a b
  have e : 2*(L.E f*L.E g) = L.rho s*(L.V f+L.V g) := by
    refine (sq_eq_sq₀ (mul_nonneg (by norm_num)
      (mul_nonneg (L.Enonneg hf.1) (L.Enonneg hg.1)))
      (mul_nonneg (L.rho0 s) (add_nonneg (L.Vnonneg _) (L.Vnonneg _)))).mp ?_
    rcases casesEq with z|z
    · rw [z] at p ⊢
      linarith only [p]
    rw [z] at p ⊢
    linarith only [p]
  rw [Tight,Vadd,cross_zero a.fits b.fits]
  linarith only [e]

lemma degenerate_shape (s : Ω → Bool) (hf : L.Valid f) (hg : L.Valid g)
    (z : L.V f + L.V g ≤ 0) :
    L.Flat s f ∧ L.Flat (flip s) g ∧ (L.rho s = 0 ∨ L.V f = L.V g) := by
  have a : L.V f = 0 := by linarith [L.Vnonneg f,L.Vnonneg g]
  have b : L.V g = 0 := by linarith [L.Vnonneg g]
  exact ⟨⟨0,fun w hw => by rw [vanishes hf.2 a w hw,zero_mul]⟩,
    ⟨0,fun w hw => by rw [vanishes hg.2 b w hw,zero_mul]⟩,.inr (a.trans b.symm)⟩

theorem equality_iff (hs : L.Balanced s) (hf : L.Valid f) (hg : L.Valid g) :
    L.Tight s f g ↔ ∃ t, L.Balanced t ∧ L.Flat t f ∧ L.Flat (flip t) g ∧
      (L.rho s = 0 ∨ L.V f = L.V g) := by
  constructor
  · intro h
    rcases lt_or_ge 0 (L.V f+L.V g) with p|z
    · exact necessary_shape hs hf hg p h
    exact ⟨s,hs,degenerate_shape s hf hg z⟩
  rintro ⟨t,h,a,b,e⟩
  exact sufficient_shape hs hf hg h a b e

section Games
variable {P : Type} [Fintype P] [DecidableEq P]

def excess (v : Game P) := fun S => D v S - v {none}

/-- The equality test can be applied to the given games themselves. -/
theorem optimal_pairs (L : Law (Finset P)) (hz : L.z = ∅)
    {s : Finset P → Bool} (hs : L.Balanced s) {v w : Game P}
    (hv : OrderRisk.superadditive v) (hw : OrderRisk.superadditive w) :
    (1-L.rho s)*(L.V (D v)+L.V (D w)) = L.V (D (v+w)) ↔
      ∃ t, L.Balanced t ∧ L.Flat t (excess v) ∧ L.Flat (flip t) (excess w) ∧
        (L.rho s = 0 ∨ L.V (D v) = L.V (D w)) := by
  have result := equality_iff hs (L.valid_excess hz hv) (L.valid_excess hz hw)
  have e (S) : D v S - v {none} + (D w S - w {none}) =
      D (v+w) S - (v {none} + w {none}) := by rw [D_add]; ring
  simp only [Tight,e,Vshift] at result
  exact result

end Games
#print axioms equality_iff
#print axioms optimal_pairs
end Risk.Law
