module
public import Shapley.Cooperation.Lotteries
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace Competition.Recall

/-!
# Two scalar equations for stationary cooperation

For player 2 a nonnegative quadratic slack is possible precisely below
the cost ceiling. For player 1 continuity in the probability of R gives
an indifferent action pair throughout the interval between the thresholds.
-/

def denominator (b : ℝ) := (1-b)*(2+b)+2*Real.sqrt (1-b)
def ceiling (b : ℝ) := b / denominator b

variable (g : Params)

lemma denominator_pos : 0 < denominator g.b := by
  unfold denominator
  have hb := g.b0
  have hk := sub_pos.mpr g.b1
  positivity

lemma ceiling_lt : ceiling g.b < g.b/(1-g.b) := by
  have h : 1-g.b < denominator g.b := by
    unfold denominator
    nlinarith [mul_pos (sub_pos.mpr g.b1) (show 0 < 1 + g.b by linarith [g.b0]),
      Real.sqrt_nonneg (1-g.b)]
  exact div_lt_div_of_pos_left g.b0 (sub_pos.mpr g.b1) h

def weight (z : ℝ) := g.c+(1-g.b)*z
def slack (z : ℝ) := g.b*z*(1+g.b*g.c)-weight g z*(z+g.c)

lemma slack_identity (z : ℝ) :
    slack g z = (g.b-g.c*denominator g.b)*z -
      (Real.sqrt (1-g.b)*z-g.c)^2 := by
  unfold slack weight denominator
  linear_combination z^2 * Real.sq_sqrt (sub_nonneg.mpr g.b1.le)

lemma upper {z : ℝ} (hz : 0 < z) (h : 0 ≤ slack g z) :
    g.c ≤ ceiling g.b := by
  rw [slack_identity] at h
  apply (le_div_iff₀ (denominator_pos g)).mpr
  apply le_of_mul_le_mul_right _ hz
  linarith [sq_nonneg (Real.sqrt (1-g.b)*z-g.c)]

lemma lower (h : g.c ≤ ceiling g.b) : ∃ z, 0 < z ∧ slack g z = 0 := by
  have ht := Real.sqrt_pos.mpr (sub_pos.mpr g.b1)
  let z := g.c / Real.sqrt (1-g.b)
  have hz := div_pos g.c0 ht
  have he : Real.sqrt (1-g.b) * z = g.c := by
    unfold z
    field_simp
  have top : 0 ≤ slack g z := by
    rw [slack_identity,he,sub_self,zero_pow (by decide : 2 ≠ 0),sub_zero]
    exact mul_nonneg (sub_nonneg.mpr ((le_div_iff₀ (denominator_pos g)).mp h)) hz.le
  have bot : slack g 0 < 0 := by
    simp [slack,weight]
    nlinarith [g.c0]
  have hc : Continuous (slack g) := by unfold slack weight; fun_prop
  obtain ⟨x,hx,ex⟩ := intermediate_value_Icc hz.le hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (slack g 0) (slack g z) from ⟨bot.le,top⟩)
  exact ⟨x,lt_of_le_of_ne hx.1 (fun h0 => by rw [← h0] at ex; exact bot.ne ex),ex⟩

/-- A mixing probability q for B at BR and the resulting values z at BL
and w at BR. The two column actions are indifferent at BR. -/
lemma column_solution (h : g.c ≤ ceiling g.b) :
    ∃ q z w : ℝ, q ∈ Set.Icc (0:ℝ) 1 ∧ 0 ≤ z ∧ z = -g.c+g.b*w ∧
      q*(g.b*z)+(1-q)*rent g.b = w ∧
      q*z+(1-q)*(rent g.b-g.c) = w := by
  obtain ⟨z,hz,eq⟩ := lower g h
  have hb := sub_pos.mpr g.b1
  have hw : 0 < weight g z := add_pos g.c0 (mul_pos hb hz)
  have hd : g.c ≤ weight g z := le_add_of_nonneg_right (mul_nonneg hb.le hz.le)
  let q := g.c / weight g z
  let w := (z+g.c)/g.b
  have hq : q * weight g z = g.c := div_mul_cancel₀ _ hw.ne'
  have hbw : g.b*w = z+g.c := by
    unfold w
    have hb0 := g.b0
    field_simp
  obtain ⟨hq0,hq1⟩ : q ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(div_pos g.c0 hw).le,(div_le_iff₀ hw).mpr (by simpa using hd)⟩
  have hwz : weight g z * w = z*(1+g.b*g.c) := by
    apply mul_left_cancel₀ g.b0.ne'
    unfold slack at eq
    rw [show g.b*(weight g z*w) = weight g z*(g.b*w) by ring,hbw]
    linarith
  have h1 : (1-q) * weight g z = (1-g.b)*z := by
    unfold weight at *
    linarith
  have hH : (1-g.b)*rent g.b = 1 := by linarith [rent_eq g.b1]
  have hl : q*(g.b*z)+(1-q)*rent g.b = w := by
    apply mul_left_cancel₀ hw.ne'
    calc
      _ = (q*weight g z)*(g.b*z)+((1-q)*weight g z)*rent g.b := by ring
      _ = _ := by rw [hq,h1,hwz]; linear_combination z*hH
  refine ⟨q,z,w,⟨hq0,hq1⟩,hz.le,by linarith,hl,?_⟩
  unfold weight at hq
  linarith

def scale (a r : ℝ) := 1-(1-a)*r*(1-r)
def gap (r : ℝ) := 1+g.a*(1-r)-g.a*g.p*scale g.a r

lemma scale_pos {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) : 0 < scale g.a r := by
  have k := mul_nonneg g.a0.le (mul_nonneg hr.1 (sub_nonneg.mpr hr.2))
  unfold scale
  nlinarith [sq_nonneg (2*r-1)]

/-- The row continuation at BL is 1-p-αpr. At BR the two actions tie.
The two other inequalities ensure obedience at TL and BL. -/
lemma row_solution (hp : 1 ≤ g.a*g.p) (lp : g.a*g.p ≤ 1+g.a) :
    ∃ r ∈ Set.Icc (0:ℝ) 1,
      1+g.a*(1-g.p+g.a*(-g.p*r)) ≤ 0 ∧
      -g.p ≤ 1-g.p+g.a*(-g.p*r) ∧
      r*(1-g.p+g.a*(-g.p*r))+(1-r)*(1+g.a*(1-g.p+g.a*(-g.p*r))) = -g.p*r := by
  have h0 : 0 ≤ gap g 0 := by unfold gap scale; linarith
  have h1 : gap g 1 ≤ 0 := by unfold gap scale; linarith
  have hc : Continuous (gap g) := by unfold gap scale; fun_prop
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (gap g 1) (gap g 0) from ⟨h1,h0⟩)
  have hs := scale_pos g hr
  unfold gap scale at e
  refine ⟨r,hr,?_,?_,?_⟩
  · have he : (1+g.a*(1-g.p+g.a*(-g.p*r)))*scale g.a r = -r*(1-r) := by
      unfold scale
      linear_combination (1+g.a*r)*e
    apply le_of_mul_le_mul_right _ hs
    rw [he,zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.1) (sub_nonneg.mpr hr.2)
  · have he : (1-g.p+g.a*(-g.p*r) - -g.p)*scale g.a r = (1-r)^2 := by
      unfold scale
      linear_combination r*e
    apply sub_nonneg.mp
    apply le_of_mul_le_mul_right _ hs
    rw [zero_mul,he]
    exact sq_nonneg _
  · linear_combination e

#print axioms upper
#print axioms column_solution
#print axioms row_solution
end Competition.Recall
