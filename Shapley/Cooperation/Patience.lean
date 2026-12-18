module
public import Shapley.Cooperation.Threshold
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section
open Filter Topology
noncomputable section
namespace Competition.Recall

/-!
# Patient column players

The two cost ceilings go to infinity at different rates. The unrestricted
ceiling has order 1/(1-b). Multiplying the recall ceiling by √(1-b)
gives a limit of exactly one half.
-/

def unrestrictedCost (b : ℝ) := b/(1-b)

def scaledCost (b : ℝ) := b/(2+(2+b)*Real.sqrt (1-b))

lemma factor {b : ℝ} (hb : b < 1) :
    denominator b = Real.sqrt (1-b) * (2+(2+b)*Real.sqrt (1-b)) := by
  unfold denominator
  linear_combination -(2+b) * Real.sq_sqrt (sub_nonneg.mpr hb.le)

theorem ratio {b : ℝ} (a : 0 < b) (h : b < 1) :
    ceiling b / unrestrictedCost b = Real.sqrt (1-b)/(2+(2+b)*Real.sqrt (1-b)) := by
  have e := sub_pos.mpr h
  have s := Real.sqrt_pos.mpr e
  rw [unrestrictedCost,ceiling,factor h]
  field_simp
  linarith only [Real.sq_sqrt e.le]

lemma scaled {b : ℝ} (h : b < 1) :
    Real.sqrt (1-b)*ceiling b = scaledCost b := by
  have s := (Real.sqrt_pos.mpr (sub_pos.mpr h)).ne'
  rw [ceiling,factor h,scaledCost,←mul_div_assoc,mul_div_mul_left _ _ s]

lemma near : ∀ᶠ b : ℝ in 𝓝[<] 1, 0 < b ∧ b < 1 :=
  (Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)).and
    eventually_mem_nhdsWithin

lemma b_limit : Tendsto (fun b : ℝ => b) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_right nhdsWithin_le_nhds

lemma gap_limit : Tendsto (fun b : ℝ => 1-b) (𝓝[<] 1) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,near.mono fun b h => sub_pos.mpr h.2⟩
  simpa only [sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub b_limit

lemma root_limit : Tendsto (fun b : ℝ => Real.sqrt (1-b)) (𝓝[<] 1) (𝓝 0) := by
  simpa only [Real.sqrt_zero] using (tendsto_nhdsWithin_iff.mp gap_limit).1.sqrt

lemma denom_limit :
    Tendsto (fun b : ℝ => 2+(2+b)*Real.sqrt (1-b)) (𝓝[<] 1) (𝓝 2) := by
  have c := tendsto_const_nhds (x := (2:ℝ)) (f := 𝓝[<] (1:ℝ))
  simpa only [mul_zero,add_zero] using c.add ((c.add b_limit).mul root_limit)

theorem disappears :
    Tendsto (fun b => ceiling b / unrestrictedCost b) (𝓝[<] 1) (𝓝 0) := by
  have h := root_limit.div denom_limit (by norm_num)
  rw [zero_div] at h
  exact h.congr' (near.mono (fun _ p => (ratio p.1 p.2).symm))

theorem rate :
    Tendsto (fun b => Real.sqrt (1-b)*ceiling b) (𝓝[<] 1) (𝓝 (1/2)) := by
  have h := b_limit.div denom_limit (by norm_num)
  exact h.congr' (near.mono fun _ p => (scaled p.2).symm)

theorem diverge : Tendsto ceiling (𝓝[<] 1) atTop ∧ Tendsto unrestrictedCost (𝓝[<] 1) atTop := by
  have h : Tendsto (fun b => Real.sqrt (1-b)) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨root_limit,near.mono (fun _ p => Real.sqrt_pos.mpr (sub_pos.mpr p.2))⟩
  constructor
  · apply (rate.pos_mul_atTop (by norm_num) h.inv_tendsto_nhdsGT_zero).congr'
    filter_upwards [near] with b hb
    have s := (Real.sqrt_pos.mpr (sub_pos.mpr hb.2)).ne'
    change Real.sqrt (1-b)*ceiling b*(Real.sqrt (1-b))⁻¹ = ceiling b
    rw [mul_comm _ (ceiling b),mul_inv_cancel_right₀ s]
  unfold unrestrictedCost
  simpa only [div_eq_mul_inv,Pi.inv_apply] using
    b_limit.pos_mul_atTop zero_lt_one gap_limit.inv_tendsto_nhdsGT_zero

#print axioms ratio
#print axioms disappears
#print axioms rate
#print axioms diverge
end Competition.Recall
