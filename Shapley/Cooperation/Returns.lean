module
public import Shapley.Cooperation.Accounting
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
open Finset MeasureTheory Filter Topology
noncomputable section
namespace BorelCompetition.Streams

/-!
# Expected discounted returns on infinite plays

Convergence holds on every path. A summable deterministic bound
justifies taking the expectation of the series. The terminal
continuation then vanishes, uniformly over all reachable histories.
-/

variable {s : Menu} {d : ℝ} {v : Val s}
variable (X : Row s) (Y : Column s) (h : Hist s) (u : Reward s)

def total (d : ℝ) (u : Reward s) (ω : Play s) := ∑' n : ℕ, d^n * stage u n ω

lemma dominates (a : 0 ≤ d) (b : d < 1) :
    ∃ f : ℕ → ℝ, Summable f ∧ ∀ (ω : Play s) n, ‖d^n * stage u n ω‖ ≤ f n := by
  obtain ⟨M,m⟩ := u.bound
  refine ⟨fun n => d^n * M,(summable_geometric_of_lt_one a b).mul_right M,?_⟩
  intro ω n
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg a n)]
  exact mul_le_mul_of_nonneg_left (m _ _) (pow_nonneg a _)

lemma converges (a : 0 ≤ d) (b : d < 1) (ω : Play s) :
    HasSum (fun n : ℕ => d^n * stage u n ω) (total d u ω) := by
  obtain ⟨_,f,g⟩ := dominates u a b
  exact (Summable.of_norm_bounded f (g ω)).hasSum

lemma total_int (a : 0 ≤ d) (b : d < 1) : Integrable (total d u) (law X Y h) := by
  have m : Measurable (total d u) :=
    Measurable.tsum (f:=fun n ω => d^n * stage u n ω)
      fun n => measurable_const.mul (stage_meas u n)
  obtain ⟨f,hf,g⟩ := dominates u a b
  apply Integrable.of_bound m.aestronglyMeasurable (∑' n, f n)
  exact Eventually.of_forall fun ω => (converges u a b ω).norm_le_of_bounded hf.hasSum (g ω)

lemma interchange (a : 0 ≤ d) (b : d < 1) :
    HasSum (fun n : ℕ => d^n * ∫ ω, stage u n ω ∂law X Y h)
      (∫ ω, total d u ω ∂law X Y h) := by
  obtain ⟨f,hf,g⟩ := dominates u a b
  have e := hasSum_integral_of_dominated_convergence (μ:=law X Y h)
    (F:=fun n ω => d^n * stage u n ω) (f:=total d u) (fun n _ => f n)
    (fun n => (measurable_const.mul (stage_meas u n)).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun ω => g ω n)
    (Eventually.of_forall fun _ => hf)
    (integrable_const _) (Eventually.of_forall (converges u a b))
  simpa only [integral_const_mul] using e

def tailValue (d : ℝ) (v : Val s) (n : ℕ) :=
  d^n * ∫ ω, v (past h n ω) ∂law X Y h

lemma initial : tailValue X Y h d v 0 = v h := by
  simp [tailValue,past_zero]

lemma vanishes (a : 0 ≤ d) (b : d < 1) (rv : Reg v) :
    Tendsto (tailValue X Y h d v) atTop (𝓝 0) := by
  obtain ⟨K,k⟩ := rv.2
  have hi : Tendsto (fun n : ℕ => d^n*K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one a b).mul_const K
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
  · exact fun _ => norm_nonneg _
  intro n
  change ‖tailValue X Y h d v n‖ ≤ d^n * K
  rw [Real.norm_eq_abs,tailValue,abs_mul,abs_of_nonneg (pow_nonneg a n)]
  exact mul_le_mul_of_nonneg_left (abs_mean _ fun _ => abs_le.mpr (k _)) (pow_nonneg a _)

lemma telescope (rv : Reg v) (fix : ∀ l, step d u X Y v l = v l) (n : ℕ) :
    (∑ i ∈ range n, d^i * ∫ ω, stage u i ω ∂law X Y h) =
      v h - tailValue X Y h d v n := by
  rw [←initial (X:=X) (Y:=Y) (d:=d) (h:=h) (v:=v),←sum_range_sub']
  apply sum_congr rfl
  intro i _
  have r := expected_step X Y h d u rv fix i
  unfold tailValue
  rw [pow_succ,←r]
  ring

theorem return_eq (a : 0 < d) (b : d < 1) :
    (∫ ω, total d u ω ∂law X Y h) = payoff (step d u X Y) h := by
  let v := payoff (step d u X Y)
  have disc := disc_step a u X Y
  have rv : Reg v := reg_payoff b disc
  have fix : ∀ l, step d u X Y v l = v l := payoff_recurs b disc
  have lim := (interchange X Y h u a.le b).tendsto_sum_nat
  simp only [telescope X Y h u rv fix] at lim
  have t := (tendsto_const_nhds (x:=v h) (f:=atTop (α:=ℕ))).sub (vanishes X Y h a.le b rv)
  rw [sub_zero] at t
  exact tendsto_nhds_unique lim t

#print axioms converges
#print axioms total_int
#print axioms return_eq
end BorelCompetition.Streams
