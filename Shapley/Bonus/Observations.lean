module
public import Shapley.Bonus.Games
public import Shapley.Uncertainty.Labels
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
open Finset MeasureTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace Bonus.Games

/-!
# Reading the Shapley mean and Kargin variance from the output law

The mean and variance below are integrals with respect to the actual
payment measure. In particular the sharp coefficient remains optimal
when expressed entirely in terms of three output measures. The rule
is never given a choice of dependence between those measures.
-/

variable {P : Type} [Fintype P] [DecidableEq P] {F : Lottery P}

def Tests (F : Lottery P) := ZeroLaw F ∧ BonusTest F ∧ Nonnegative F ∧ Relabeling F

lemma Tests.law (h : Tests F) (v : Game P) : F.law v = uniformLaw v :=
  (characterization F).mp h v

lemma finite_weight (P : Type) [Fintype P] [DecidableEq P] :
    uniform P ≠ ∞ := by
  rw [uniform,ENNReal.inv_ne_top]
  exact_mod_cast Fintype.card_ne_zero

lemma positive_weight (P : Type) [Fintype P] [DecidableEq P] :
    0 < uniform P :=
  ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

theorem integrable (h : Tests F) (v : Game P) (f : Pay P → ℝ) :
    Integrable f (F.law v) := by
  rw [h.law,uniformLaw,mix,integrable_finsetSum_measure]
  exact fun _ _ => (integrable_dirac enorm_lt_top).smul_measure (finite_weight P)

theorem integrate (h : Tests F) (v : Game P) (f : Pay P → ℝ) :
    (∫ x, f x ∂F.law v) = 𝔼 π : Order P, f (vector v π) := by
  have a := integrable h v f
  rw [h.law,uniformLaw,mix] at a ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp a),
    Fintype.expect_eq_sum_div_card]
  simp only [integral_smul_measure,integral_dirac,smul_eq_mul,←Finset.mul_sum,
    uniform,ENNReal.toReal_inv,ENNReal.toReal_natCast,div_eq_inv_mul]

def meanPay (μ : Measure (Pay P)) (i : P) := ∫ x, x i ∂μ

def risk (μ : Measure (Pay P)) (i : P) := ∫ x, (x i - meanPay μ i)^2 ∂μ

theorem mean (h : Tests F) (v : Game P) (i : P) :
    meanPay (F.law v) i = Shares.shapley (coordinates.symm v) i := by
  obtain ⟨a,rfl⟩ := coordinates.surjective v
  rw [meanPay,integrate h,Equiv.symm_apply_apply,in_vector]
  exact Shares.marginal_mean a i

theorem variance (h : Tests F) (v : Game P) (i : P) :
    risk (F.law v) i = OrderRisk.uncertainty v.val i := by
  rw [risk,meanPay,integrate h,integrate h]
  rfl

theorem efficient (h : Tests F) (v : Game P) :
    ∀ᵐ x ∂F.law v, ∑ i, x i = v.val univ := by
  obtain ⟨a,rfl⟩ := coordinates.surjective v
  apply ae_iff.mpr
  rw [h.law,uniformLaw,mix_apply]
  apply sum_eq_zero
  intro π _
  apply ite_eq_right
  intro e
  apply e
  rw [in_vector,marginal_eq,to_game,Bonus.efficient]

def combine (v w : Game P) : Game P := ⟨v.val + w.val,by simp [v.property,w.property]⟩

def Bound (F : Lottery P) (i : P) (C : ℝ) : Prop :=
  ∀ v w : Game P, OrderRisk.superadditive v.val → OrderRisk.superadditive w.val →
    C * (risk (F.law v) i + risk (F.law w) i) ≤ risk (F.law (combine v w)) i

lemma transfer (h : Tests F) (i : P) (C : ℝ) : Bound F i C ↔ OrderRisk.Labels.Bound i C := by
  constructor
  · intro a v w hv hw
    have r := a ⟨v,hv.1⟩ ⟨w,hw.1⟩ hv hw
    rw [variance h,variance h,variance h] at r
    exact r
  intro a v w hv hw
  rw [variance h,variance h,variance h]
  exact a v.val w.val hv hw

theorem sharp (h : Tests F) (i : P) (n : 2 ≤ Fintype.card P) :
    IsGreatest {C | Bound F i C} (Risk.Balance.coefficient (Fintype.card P - 1)) := by
  have e : {C | Bound F i C} = {C | OrderRisk.Labels.Bound i C} :=
    Set.ext (transfer h i)
  rw [e]
  exact OrderRisk.Labels.sharp i n

#print axioms integrable
#print axioms integrate
#print axioms efficient
#print axioms mean
#print axioms variance
#print axioms sharp
end Bonus.Games
