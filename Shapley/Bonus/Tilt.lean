module
public import Shapley.Bonus.Parity
public import Shapley.Bonus.Shares
public import Mathlib.Basic.ENNReal.BigOperators

@[expose] public section
open Finset MeasureTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace Bonus.Parity

/-!
# All tilts by parity as actual payout rules

For every tilt in [-1,1], each coordinate has its original distribution.
No nonzero tilt preserves symmetry of the full distribution of rank
vectors. At the endpoint one half of these vectors disappear. In the
interior the counterexample has full support.
-/

variable {P : Type} [Fintype P] [DecidableEq P]

abbrev Tilt := Set.Icc (-1:ℝ) 1

lemma order_pos (P : Type) [Fintype P] [DecidableEq P] :
    0 < (Fintype.card (Order P):ℝ) := by
  exact_mod_cast Fintype.card_pos_iff.mpr ⟨Fintype.equivFin P⟩

lemma nonnegative (a : Tilt) (π : Order P) : 0 ≤ mass a.val π := by
  apply div_nonneg _ (order_pos P).le
  rcases either π with e|e <;> rw [e] <;> linarith [a.property.1,a.property.2]

def weights (a : Tilt) (π : Order P) := ENNReal.ofReal (mass a.val π)

lemma real_weight (a : Tilt) (π : Order P) : (weights a π).toReal = mass a.val π :=
  ENNReal.toReal_ofReal (nonnegative a π)

lemma base_weight (π : Order P) (a : Tilt) (ha : a.val = 0) : weights a π = uniform P := by
  simp [weights,mass,ha,uniform,ENNReal.ofReal_inv_of_pos (order_pos P)]

variable (h : 4 ≤ Fintype.card P)
include h

lemma total (a : Tilt) : (∑ π : Order P, weights a π) = 1 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card P by omega)
  have e : (∑ π : Order P, mass a.val π) = 1 := by
    simpa [(order_pos P).ne'] using same h i a.val (fun _ => 1)
  unfold weights
  rw [←ENNReal.ofReal_sum_of_nonneg (fun π _ => nonnegative a π),e,ENNReal.ofReal_one]

def rule (a : Tilt) : Rule P where
  law v := mix (weights a) (fun π => award v (last π))
  prob _ := ⟨by simpa [mix_apply] using total h a⟩

lemma representation (a : Tilt) : ByOrder (rule h a) (weights a) :=
  fun _ _ => mix_apply _ _ _

theorem tests (a : Tilt) : Local (rule h a) ∧ StartsZero (rule h a) ∧ Voting (rule h a) :=
  (representation h a).tests

lemma individual_sum (a : Tilt) (v : Plan P) (i : P) (E : Set ℝ) :
    (rule h a).law v {x | x i ∈ E} =
      ENNReal.ofReal (∑ π : Order P, mass a.val π *
        (if marginal v π i ∈ E then 1 else 0)) := by
  rw [representation,ENNReal.ofReal_sum_of_nonneg (fun π _ => mul_nonneg (nonnegative a π)
    (by split <;> norm_num))]
  apply sum_congr rfl
  intro π _
  by_cases m : marginal v π i ∈ E <;> rw [marginal_eq] at m <;>
    simp [weights,marginal_eq,m]

def zero : Tilt := ⟨0,by norm_num,by norm_num⟩
def evenOnly : Tilt := ⟨1,by norm_num,le_rfl⟩
def full : Tilt := ⟨1/2,by norm_num,by norm_num⟩

lemma base_rule : rule h zero = randomOrder P := by
  apply (uniform_by_order _).mp
  have e : (weights zero : Order P → ℝ≥0∞) = fun _ => uniform P :=
    funext fun π => base_weight π _ rfl
  rw [←e]
  exact representation _ _

theorem separate (a : Tilt) (v : Plan P) (i : P) (E : Set ℝ) :
    (rule h a).law v {x | x i ∈ E} = (randomOrder P).law v {x | x i ∈ E} := by
  rw [←base_rule h,individual_sum,individual_sum]
  exact congrArg ENNReal.ofReal
    ((individual h i a.val v (fun x => if x ∈ E then 1 else 0)).trans
      (individual h i zero.val v (fun x => if x ∈ E then 1 else 0)).symm)

theorem symmetric_mean (a : Tilt) (e : Equiv.Perm P) (v : Plan P) (i : P) :
    ∑ π : Order P, mass a.val π * marginal (Label.plan e v) π (e i) =
      ∑ π : Order P, mass a.val π * marginal v π i := by
  rw [individual h (e i) a.val (Label.plan e v) (fun x => x),
    individual h i a.val v (fun x => x)]
  congr 1
  symm
  apply Fintype.sum_equiv (Label.order e)
  intro π
  rw [marginal_eq,marginal_eq,Label.last_equivariant,Label.award_at]

theorem joint_iff (a : Tilt) : Symmetric (rule h a) ↔ a.val = 0 := by
  constructor
  · intro hs
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card P by omega)
    let π : Order P := Fintype.equivFin P
    have all := exchangeable (representation h a) hs
    have e : weights a (flip h i π) = weights a π := by rw [all]
    have q := congrArg ENNReal.toReal e
    rw [real_weight,real_weight,mass,mass,negate] at q
    have r := (div_left_inj' (order_pos P).ne').mp q
    rcases either π with p|p <;> rw [p] at r <;> linarith
  intro p
  have e : a = zero := Subtype.ext p
  rw [e,base_rule]
  exact uniform_sym ((uniform_by_order _).mpr rfl)

theorem half :
    2 * (univ.filter (fun π : Order P => parity π = 1)).card = Fintype.card (Order P) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card P by omega)
  have eq : (univ.filter (fun π : Order P => parity π = 1)).card =
      (univ.filter (fun π : Order P => ¬ parity π = 1)).card := by
    apply card_bij (fun π _ => flip h i π)
    · intro π hp
      have p := (mem_filter.mp hp).2
      norm_num [negate,p]
    · intro π _ τ _ e
      simpa only [twice] using congrArg (flip h i) e
    intro π hp
    have p := (either π).resolve_left (mem_filter.mp hp).2
    exact ⟨flip h i π,by simp [negate,p],twice h i π⟩
  rw [two_mul]
  simpa only [←eq,card_univ] using
    (card_filter_add_card_filter_not (s:=univ) (fun π : Order P => parity π = 1))

theorem support (π : Order P) :
    (rule h evenOnly).law pairs {marginal pairs π} ≠ 0 ↔ parity π = 1 := by
  rw [marginal_eq,(representation h _).rank_mass,←pos_iff_ne_zero,
    weights,ENNReal.ofReal_pos]
  have p := order_pos P
  rcases either π with e|e
  · exact iff_of_true (div_pos (by norm_num [e,evenOnly]) p) e
  norm_num [mass,evenOnly,e]

theorem full_support :
    (∀ π : Order P, 0 < (rule h full).law pairs {marginal pairs π}) ∧
      ¬ Symmetric (rule h full) := by
  constructor
  · intro π
    rw [marginal_eq,(representation h _).rank_mass,weights,ENNReal.ofReal_pos]
    exact (witness h).1 π
  rw [joint_iff]
  norm_num [full]

#print axioms separate
#print axioms symmetric_mean
#print axioms joint_iff
#print axioms half
#print axioms support
#print axioms full_support
end Bonus.Parity
