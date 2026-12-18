module
public import Shapley.Cooperation.Streams
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace BorelCompetition.Streams

/-!
# One step of discounted accounting under the path measure

The next move conditional on a prefix is a product measure. Fubini
therefore gives precisely the iterated integral in the recursive test.
This calculation also applies after a change of either strategy.
-/

variable {s : Menu} {v : Val s}
variable (X : Row s) (Y : Column s) (h : Hist s) (d : ℝ) (u : Reward s)

def stage (n : ℕ) (ω : Play s) : ℝ := u.u (ω (n+1)).1 (ω (n+1)).2

lemma stage_meas (n : ℕ) : Measurable (stage u n) :=
  u.meas.comp (measurable_pi_apply (n+1))

lemma stage_int (n : ℕ) : Integrable (stage u n) (law X Y h) := by
  obtain ⟨K,k⟩ := u.bound
  exact Integrable.of_bound (stage_meas u n).aestronglyMeasurable K
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact k _ _)

lemma past_int (rv : Reg v) (n : ℕ) :
    Integrable (fun ω => v (past h n ω)) (law X Y h) := by
  obtain ⟨K,k⟩ := rv.2
  apply Integrable.of_bound (rv.1 (past_chart h n)).aestronglyMeasurable K
  exact Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_le.mpr (k _)

def amount (v : Val s) (l : Hist s) (a : Pair s) : ℝ := u.u a.1 a.2 + d*v (a::l)

lemma amount_bound (rv : Reg v) : ∃ K, ∀ l a, |amount d u v l a| ≤ K := by
  obtain ⟨M,m⟩ := u.bound
  obtain ⟨K,k⟩ := rv.2
  refine ⟨M + |d| * K,fun l a => (abs_add_le _ _).trans (add_le_add (m _ _) ?_)⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (k _)) (abs_nonneg _)

lemma one_step (rv : Reg v) (l : Hist s) :
    (∫ a, amount d u v l a ∂(X.law l).prod (Y.law l)) = step d u X Y v l := by
  have m : Measurable (amount d u v l) :=
    u.meas.add (measurable_const.mul (rv.1 (.cons (.const l) measurable_fst measurable_snd)))
  obtain ⟨K,k⟩ := amount_bound d u rv
  exact integral_prod_symm _ (Integrable.of_bound m.aestronglyMeasurable K
    (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact k _ _))

theorem account (rv : Reg v) (fix : ∀ l, step d u X Y v l = v l) (n : ℕ) :
    (∫ ω, stage u n ω + d*v (past h (n+1) ω) ∂law X Y h) =
      ∫ ω, v (past h n ω) ∂law X Y h := by
  let f := fun z : Prefix s n × Pair s => amount d u v (record h n z.1) z.2
  let G := fun ω : Play s => (takePlay s n ω,ω (n+1))
  have mg : Measurable G := (measurable_takePlay s n).prodMk (measurable_pi_apply _)
  have c : Chart (fun z : Prefix s n × Pair s => z.2 :: record h n z.1) :=
    .cons ((record_chart h n).pull measurable_fst) measurable_snd.fst measurable_snd.snd
  have mf : Measurable f := (u.meas.comp measurable_snd).add (measurable_const.mul (rv.1 c))
  have b : Integrable f ((law X Y h).map (takePlay s n) ⊗ₘ moves X Y h n) := by
    obtain ⟨K,k⟩ := amount_bound d u rv
    exact Integrable.of_bound mf.aestronglyMeasurable K
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact k _ _)
  calc
    _ = ∫ z, f z ∂(law X Y h).map G :=
      (integral_map mg.aemeasurable mf.aestronglyMeasurable).symm
    _ = ∫ t, v (record h n t) ∂(law X Y h).map (takePlay s n) := by
      unfold G
      rw [step_law,Measure.integral_compProd b]
      apply congrArg (fun g : Prefix s n → ℝ => ∫ t, g t ∂(law X Y h).map (takePlay s n))
      funext t
      rw [moves_eq]
      exact (one_step X Y d u rv _).trans (fix _)
    _ = _ := integral_map (measurable_takePlay s n).aemeasurable
      (rv.1 (record_chart h n)).aestronglyMeasurable

lemma expected_step (rv : Reg v) (fix : ∀ l, step d u X Y v l = v l) (n : ℕ) :
    (∫ ω, stage u n ω ∂law X Y h) + d * (∫ ω, v (past h (n+1) ω) ∂law X Y h) =
      ∫ ω, v (past h n ω) ∂law X Y h := by
  rw [←account X Y h d u rv fix n,
    integral_add (stage_int X Y h u n) ((past_int X Y h rv (n+1)).const_mul d),integral_const_mul]

#print axioms one_step
#print axioms expected_step
end BorelCompetition.Streams
