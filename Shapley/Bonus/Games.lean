module
public import Shapley.Bonus.Shares
public import Shapley.Uncertainty.Orders

@[expose] public section
open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace Bonus.Games

/-!
# The two exact theorems on characteristic functions

A game specifies a real worth for each coalition, with zero worth for
the empty coalition. The bonus, quota and pair-counting tests here
refer only to those worths and the output measures. No regularity in
the game argument and no prior coupling of the measures is assumed.
-/

abbrev Game (P : Type) := {v : Finset P → ℝ // v ∅ = 0}

structure Lottery (P : Type) where
  law : Game P → Measure (Pay P)
  prob : ∀ v, IsProbabilityMeasure (law v)

attribute [instance] Lottery.prob

variable {P : Type}

def blank (P : Type) : Game P := ⟨fun _ => 0,rfl⟩

def raise (v : Game P) (T : Team P) (d : ℝ) : Game P :=
  ⟨fun S => v.val S + if T.val ⊆ S then d else 0,by simp [v.property,T.property.ne_empty]⟩

def countPairs (P : Type) : Game P := ⟨fun S => S.card.choose 2,by simp⟩

def rename (e : Equiv.Perm P) : Pay P ≃ᵐ Pay P :=
  MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl ℝ)

def ZeroLaw (F : Lottery P) := F.law (blank P) = Measure.dirac 0

def Relabeling (F : Lottery P) : Prop :=
  ∀ e : Equiv.Perm P, (F.law (countPairs P)).map (rename e) = F.law (countPairs P)

variable [Fintype P]

def threshold (k : Rank P) : Game P :=
  ⟨fun S => if k.val < S.card then 1 else 0,by simp⟩

def Nonnegative (F : Lottery P) : Prop :=
  ∀ k, ∀ᵐ x ∂F.law (threshold k), ∀ i, 0 ≤ x i

variable [DecidableEq P]

def BonusTest (F : Lottery P) : Prop :=
  ∀ v T d, 0 < d → Match (F.law v) (F.law (raise v T d))
    (fun x y => ∃ i : ↥T.val, y = x + Pi.single i.val d)

/-- Marginal contributions, evaluated directly on the input worths. -/
def vector (v : Game P) (π : Order P) : Pay P :=
  fun i => OrderRisk.marginal v.val i π

def uniformLaw (v : Game P) := mix (fun _ => uniform P) (vector v)

def orderLaw (p : Order P → ℝ≥0∞) (v : Game P) := mix p (vector v)

def coordinates : Plan P ≃ Game P :=
  Equiv.ofBijective (fun a => ⟨worth a,worth_zero a⟩) <| by
    constructor
    · intro a b e
      exact worth_inj (congrArg Subtype.val e)
    intro v
    obtain ⟨a,e⟩ := exists_plan v.val v.property
    exact ⟨a,Subtype.ext e⟩

lemma to_game (a : Plan P) : (coordinates a).val = worth a := rfl

lemma in_vector (a : Plan P) : vector (coordinates a) = marginal a := rfl

lemma in_blank : coordinates (0 : Plan P) = blank P := by
  apply Subtype.ext
  funext S
  simp [to_game,worth,blank]

lemma in_bonus (a : Plan P) (T : Team P) (d : ℝ) :
    coordinates (a + Pi.single T d) = raise (coordinates a) T d := by
  apply Subtype.ext
  funext S
  rw [to_game,worth_add,worth_single]
  by_cases e : T.val ⊆ S <;> simp [raise,e,to_game]

lemma in_quota (k : Rank P) : coordinates (quota k) = threshold k :=
  Subtype.ext (funext (worth_quota k))

lemma in_pairs : coordinates (pairs (P:=P)) = countPairs P :=
  Subtype.ext (funext worth_pairs)

variable (F : Lottery P)

def pull : Rule P where
  law a := F.law (coordinates a)
  prob _ := F.prob _

lemma zero_iff : StartsZero (pull F) ↔ ZeroLaw F := by
  simp only [StartsZero,pull,in_blank,ZeroLaw]

lemma local_iff : Local (pull F) ↔ BonusTest F := by
  simp only [Local,pull,in_bonus,BonusTest]
  constructor
  · intro h v
    obtain ⟨a,rfl⟩ := coordinates.surjective v
    exact h a
  exact fun h a => h (coordinates a)

lemma voting_iff : Voting (pull F) ↔ Nonnegative F := by
  simp only [Voting,pull,in_quota,Nonnegative]

lemma symmetry_iff : Symmetric (pull F) ↔ Relabeling F := by
  simp only [Symmetric,pull,in_pairs,Relabeling]
  constructor
  · intro h e
    ext E _
    rw [(rename e).map_apply]
    exact h e E
  intro h e E
  exact ((rename e).map_apply (μ:=F.law (countPairs P)) E).symm.trans
    (congrArg (fun μ : Measure (Pay P) => μ E) (h e))

def BySelector (p : Selector P → ℝ≥0∞) :=
  ∑ σ, p σ = 1 ∧ ∀ v, F.law v = mix p (award (coordinates.symm v))

lemma selector_iff (p : Selector P → ℝ≥0∞) :
    Represents (pull F) p ↔ BySelector F p := by
  constructor
  · intro h
    refine ⟨h.total,?_⟩
    intro v
    obtain ⟨a,rfl⟩ := coordinates.surjective v
    rw [Equiv.symm_apply_apply]
    exact h.mix_eq a
  intro h a E
  change F.law (coordinates a) E = _
  rw [h.2,Equiv.symm_apply_apply,mix_apply]

theorem representation :
    ZeroLaw F ∧ BonusTest F ↔ ∃! p, BySelector F p := by
  rw [←zero_iff,←local_iff,and_comm,representation_iff]
  simp only [selector_iff]

def ByOrderLaw (p : Order P → ℝ≥0∞) :=
  ∑ π, p π = 1 ∧ ∀ v, F.law v = orderLaw p v

lemma order_iff (p : Order P → ℝ≥0∞) : ByOrder (pull F) p ↔ ByOrderLaw F p := by
  constructor
  · intro h
    refine ⟨h.total,?_⟩
    intro v
    obtain ⟨a,rfl⟩ := coordinates.surjective v
    ext E _
    simp only [orderLaw,in_vector,mix_apply,marginal_eq]
    exact h a E
  intro h a E
  change F.law (coordinates a) E = _
  simp only [h.2,orderLaw,in_vector,mix_apply,marginal_eq]

theorem ordered :
    ZeroLaw F ∧ BonusTest F ∧ Nonnegative F ↔ ∃! p, ByOrderLaw F p := by
  rw [←zero_iff,←local_iff,←voting_iff,and_left_comm,orders]
  simp only [order_iff]

/-- The full joint law follows from the four tests on normalized games. -/
theorem characterization :
    ZeroLaw F ∧ BonusTest F ∧ Nonnegative F ∧ Relabeling F ↔
      ∀ v, F.law v = uniformLaw v := by
  rw [←zero_iff,←local_iff,←voting_iff,←symmetry_iff,Bonus.characterization,
    ←uniform_by_order,order_iff]
  exact ⟨fun h => h.2,fun h => ⟨uniform_total P,h⟩⟩

#print axioms representation
#print axioms ordered
#print axioms characterization
end Bonus.Games
