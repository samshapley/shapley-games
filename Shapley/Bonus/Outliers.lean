module
public import Shapley.Bonus.Rate
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
open MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section
namespace Bonus.Outliers

/-!
# Probability bounds alone give no control of the mean

With a small fixed probability multiply the entire payment vector by
a large positive factor. Use the same coin and order in each comparison.
The voting and symmetry tests are exact. Even a fixed one-player dividend
can have unbounded mean payout as the factor grows.
-/

variable {P : Type} [Fintype P] [DecidableEq P]

abbrev Chance := Set.Icc (0:ℝ) 1
abbrev Draw (P : Type) [Fintype P] := Bool × Order P

def weight (p : Chance) (a : Draw P) : ℝ≥0∞ :=
  (if a.1 then ENNReal.ofReal p.val else ENNReal.ofReal (1-p.val)) * uniform P

def pay (M : ℝ) (v : Plan P) (a : Draw P) :=
  if a.1 then M • marginal v a.2 else marginal v a.2

lemma total (P : Type) [Fintype P] [DecidableEq P] (p : Chance) :
    (∑ a : Draw P, weight p a) = 1 := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [weight,ite_true,Bool.false_eq_true,ite_false,←Finset.mul_sum,uniform_total,mul_one]
  rw [←ENNReal.ofReal_add p.property.1 (sub_nonneg.mpr p.property.2)]
  simp

def rule (p : Chance) (M : ℝ) : Rule P where
  law v := mix (weight p) (pay M v)
  prob _ := ⟨by simpa [mix_apply] using total P p⟩

lemma formula (p : Chance) (M : ℝ) (v : Plan P) (E : Set (Pay P)) :
    (rule p M).law v E =
      ENNReal.ofReal p.val * (randomOrder P).law v ((fun x => M • x) ⁻¹' E) +
      ENNReal.ofReal (1-p.val) * (randomOrder P).law v E := by
  simp only [rule,mix_apply,Fintype.sum_prod_type,Fintype.sum_bool,weight,pay,ite_true,
    Bool.false_eq_true,ite_false,randomOrder,Set.mem_preimage,mul_sum,mul_ite,mul_zero]

lemma law_mix (p : Chance) (M : ℝ) (v : Plan P) :
    (rule p M).law v = mix (weight p) (pay M v) := rfl

def bad (x : Draw P) : Prop := x.1 = true

lemma failure_mass (p : Chance) :
    (∑ x : Draw P, if bad x then weight p x else 0) ≤ ENNReal.ofReal p.val := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [bad,weight,ite_true,Bool.false_eq_true,ite_false,←Finset.mul_sum,uniform_total,
    mul_one,sum_const_zero,add_zero,le_refl]

lemma regular_step (M : ℝ) (v w : Plan P) (T : Team P) (d : ℝ)
    (e : w = v + Pi.single T d) (x : Draw P) (h : ¬ bad x) :
    ∃ i : ↥T.val, pay M w x = pay M v x + Pi.single i.val d := by
  unfold bad at h
  refine ⟨last x.2 T,?_⟩
  simp only [pay,ite_eq_right h,marginal_eq,e,award_add,award_single]

lemma matched (p : Chance) (M : ℝ) (v w : Plan P) (T : Team P) (d : ℝ)
    (e : w = v + Pi.single T d) :
    Stability.ApproxMatch ((rule p M).law v) ((rule p M).law w)
      (fun x y => ∃ i : ↥T.val, y = x + Pi.single i.val d) (ENNReal.ofReal p.val) := by
  rw [law_mix,law_mix]
  exact Sharpness.exception (P:=P) (X:=Draw P) (ENNReal.ofReal p.val) (weight p)
    (pay M v) (pay M w) (fun x y => ∃ i : ↥T.val, y = x + Pi.single i.val d)
    bad (regular_step M v w T d e) (failure_mass p)

theorem imperfect (p : Chance) (M : ℝ) :
    Stability.LocalError (rule (P:=P) p M) (ENNReal.ofReal p.val) := by
  intro v T d _
  obtain ⟨w,eq,_⟩ := Sharpness.near v T d
  rw [←eq]
  exact matched p M v w T d eq

theorem passes (p : Chance) {M : ℝ} (h : 0 ≤ M) :
    Stability.passes (rule (P:=P) p M) (ENNReal.ofReal p.val) := by
  have z := (characterization (randomOrder P)).mpr rfl
  refine ⟨imperfect p M,?_,?_,?_⟩
  · unfold StartsZero
    ext E _
    rw [formula,show (randomOrder P).law 0 = Measure.dirac 0 from z.1]
    by_cases e : (0 : Pay P) ∈ E
    · simp [e,←ENNReal.ofReal_add p.property.1 (sub_nonneg.mpr p.property.2)]
    simp [e,Measure.dirac_apply]
  · intro k
    apply ae_iff.mpr
    rw [show (rule p M).law (quota k) = mix (weight p) (pay M (quota k)) from rfl,mix_apply]
    apply sum_eq_zero
    intro x _
    apply ite_eq_right
    intro fail
    apply fail
    intro i
    have ok : 0 ≤ marginal (quota k) x.2 i := by
      rw [marginal_eq]
      exact (good_iff _).mpr ⟨x.2,rfl⟩ k i
    unfold pay
    split
    · exact mul_nonneg h ok
    exact ok
  intro e E
  rw [formula,formula,z.2.2.2 e E]
  have a : (fun x : Pay P => M • x) ⁻¹' ((fun x => x ∘ e) ⁻¹' E) =
      (fun x => x ∘ e) ⁻¹' ((fun x => M • x) ⁻¹' E) := rfl
  rw [a,z.2.2.2 e]

def solo (i : P) : Plan P := Pi.single (⟨{i},by simp⟩ : Team P) 1

lemma solo_law (i : P) : (randomOrder P).law (solo i) = Measure.dirac (Pi.single i 1) := by
  let T : Team P := ⟨{i},by simp⟩
  have f (π : Order P) : marginal (solo i) π = Pi.single i 1 := by
    rw [marginal_eq,solo,award_single]
    exact congrArg (fun j => (Pi.single j 1 : Pay P)) (mem_singleton.mp (last π T).property)
  ext E _
  simp only [randomOrder,mix_apply,f,Measure.dirac_apply]
  by_cases h : (Pi.single i 1 : Pay P) ∈ E
  · simpa [h] using uniform_total P
  simp [h]

lemma mean (p : Chance) (M : ℝ) (i : P) :
    (∫ x, x i ∂(rule p M).law (solo i)) = p.val*M+(1-p.val) := by
  let y : Pay P := Pi.single i 1
  have law : (rule p M).law (solo i) = ENNReal.ofReal p.val • Measure.dirac (M • y) +
      ENNReal.ofReal (1-p.val) • Measure.dirac y := by
    ext E _
    rw [formula,solo_law]
    simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply,
      Set.indicator,Set.mem_preimage,y,Pi.one_apply]
  rw [law,integral_add_measure
    ((integrable_dirac (enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure,y,ENNReal.toReal_ofReal p.property.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)]

theorem unbounded (i : P) (p : Chance) (hp : 0 < p.val) (B : ℝ) :
    ∃ F : Rule P, Stability.passes F (ENNReal.ofReal p.val) ∧
      (∫ x, x i ∂(randomOrder P).law (solo i)) = 1 ∧
      B < (∫ x, x i ∂F.law (solo i)) - 1 := by
  let M := 1+(|B|+1)/p.val
  have h : 0 ≤ M := by unfold M; positivity
  refine ⟨rule p M,passes p h,by simp [solo_law],?_⟩
  rw [mean]
  have e : p.val*M = p.val + (|B|+1) := by unfold M; field_simp
  linarith only [e,le_abs_self B]

#print axioms passes
#print axioms unbounded
end Bonus.Outliers
