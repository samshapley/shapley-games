module
public import Shapley.Cooperation.Histories
public import Shapley.Cooperation.Recall
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace BorelCompetition.Binary
open Competition (Lot)
open Competition.Recall (Chance toss)

/-!
# Binary probability kernels and finite lotteries

Both players have exactly two moves. A measure is uniquely determined
by its mass at the second move. This works separately after every finite
history, even when no finite bound is imposed on a deviator's memory.
-/

structure Moves (A : Type) where
  lo : A
  hi : A
  ne : lo ≠ hi
  both : ∀ a, a = lo ∨ a = hi

def rowMoves : Moves Bool := ⟨false,true,Bool.false_ne_true,fun b => by cases b <;> simp⟩

def colMoves : Moves (Col two) where
  lo := L two
  hi := Competition.Recall.right
  ne := by
    intro e
    exact (zero_ne_one : (0:ℝ) ≠ 1) (congrArg Subtype.val e)
  both a := by
    rcases (show a.val = 0 ∨ a.val = 1 from a.property) with h|h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

variable {A : Type}

lemma Moves.finite (m : Moves A) : Finite A := by
  apply Finite.of_surjective (fun b : Bool => if b then m.hi else m.lo)
  intro a
  rcases m.both a with rfl|rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

lemma all_adapted {D : Type} [MeasurableSpace D] (v : Hist two → D) : Adapted v := by
  let : Finite (Col two) := colMoves.finite
  apply (adapted_iff v).mpr
  intro n
  exact measurable_of_finite _

namespace Moves
variable (m : Moves A)

def chance (l : Lot A) : Chance :=
  ⟨l.E (fun x => if x = m.hi then 1 else 0),
    l.lower (by intro x; split <;> norm_num),l.upper (by intro x; split <;> norm_num)⟩

lemma toss_chance (p : Chance) : m.chance (toss p m.lo m.hi) = p := by
  apply Subtype.ext
  simp [chance,toss,Lot.E,m.ne]

lemma evaluate (l : Lot A) (f : A → ℝ) :
    l.E f = (m.chance l).val * f m.hi + (1-(m.chance l).val) * f m.lo := by
  induction l with
  | sure a =>
    rcases m.both a with rfl|rfl <;> simp [chance,Lot.E,m.ne]
  | mix t _ _ l r a b =>
    rw [Lot.E,a,b]
    simp only [chance,Lot.E]
    ring

variable [MeasurableSpace A] [MeasurableSingletonClass A]

def coin (p : Chance) : Measure A :=
  ENNReal.ofReal p.val • Measure.dirac m.hi +
    ENNReal.ofReal (1-p.val) • Measure.dirac m.lo

instance prob (p : Chance) : IsProbabilityMeasure (m.coin p) := by
  constructor
  simp only [coin,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [←ENNReal.ofReal_add p.property.1 (sub_nonneg.mpr p.property.2)]
  simp

lemma high (p : Chance) : (m.coin p).real {m.hi} = p.val := by
  simp [coin,Measure.real,m.ne,ENNReal.toReal_ofReal p.property.1]

lemma integrate (p : Chance) (f : A → ℝ) :
    (∫ x, f x ∂m.coin p) = p.val * f m.hi + (1-p.val)*f m.lo := by
  unfold coin
  rw [integral_add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,integral_dirac,smul_eq_mul,
    ENNReal.toReal_ofReal p.property.1,ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)]

lemma ext {μ ν : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ.real {m.hi} = ν.real {m.hi}) : μ = ν := by
  let : Finite A := m.finite
  have e : ({m.hi} : Set A)ᶜ = {m.lo} := by
    ext x
    rcases m.both x with rfl|rfl <;> simp [m.ne,m.ne.symm]
  have all (ρ : Measure A) [IsProbabilityMeasure ρ] :
      ρ.real {m.hi} + ρ.real {m.lo} = 1 := by
    rw [←e]
    exact probReal_add_probReal_compl (measurableSet_singleton _)
  apply ext_iff_measureReal_singleton.mpr
  intro x
  rcases m.both x with rfl|rfl
  · linarith [all μ,all ν]
  · exact h

lemma pure_low (p : Chance) : m.coin p = Measure.dirac m.lo ↔ p.val = 0 := by
  constructor
  · intro h
    rw [←m.high p,h]
    simp [Measure.real,m.ne]
  intro h
  apply m.ext
  rw [m.high,h]
  simp [Measure.real,m.ne]

lemma pure_high (p : Chance) : m.coin p = Measure.dirac m.hi ↔ p.val = 1 := by
  constructor
  · intro h
    rw [←m.high p,h]
    simp [Measure.real]
  intro h
  apply m.ext
  rw [m.high,h]
  simp [Measure.real]

def bias (μ : Measure A) [IsProbabilityMeasure μ] : Chance :=
  ⟨μ.real {m.hi},measureReal_nonneg,measureReal_le_one⟩

lemma reconstruct (μ : Measure A) [IsProbabilityMeasure μ] : m.coin (m.bias μ) = μ :=
  m.ext (m.high _)

def convertLot (X : Hist two → Lot A) : Strategy two A where
  law h := m.coin (m.chance (X h))
  prob _ := inferInstance
  adapted := all_adapted (fun h => m.coin (m.chance (X h)))

lemma integral_eq (X : Hist two → Lot A) (h : Hist two) (f : A → ℝ) :
    (∫ x, f x ∂(m.convertLot X).law h) = (X h).E f :=
  (m.integrate (m.chance (X h)) f).trans (m.evaluate (X h) f).symm

omit [MeasurableSingletonClass A] in
lemma equal_strategy {X Y : Strategy two A} (h : ∀ k, X.law k = Y.law k) : X = Y := by
  cases X
  cases Y
  simp only [Strategy.mk.injEq]
  exact funext h

theorem all_strategies : Function.Surjective m.convertLot := by
  intro X
  refine ⟨fun h => toss (m.bias (X.law h)) m.lo m.hi,equal_strategy ?_⟩
  intro h
  change m.coin (m.chance (toss (m.bias (X.law h)) m.lo m.hi)) = _
  rw [m.toss_chance,m.reconstruct]

#print axioms integrate
#print axioms all_strategies
end Moves
end BorelCompetition.Binary
