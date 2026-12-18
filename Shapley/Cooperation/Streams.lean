module
public import Shapley.Cooperation.Histories
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section
open Finset Preorder MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace BorelCompetition.Streams

/-!
# A probability measure on entire plays from every history

A path starts at an arbitrary finite public history. Slot zero is a
fixed placeholder for initialization of the Ionescu–Tulcea construction.
The first action pair is at slot one. The history fed to a strategy
contains exactly the pairs already played, most recent first.
-/

abbrev Pair (s : Menu) := Bool × Col s
abbrev Play (s : Menu) := ℕ → Pair s
abbrev Prefix (s : Menu) (n : ℕ) := (i : Iic n) → Pair s

variable {s : Menu}

def record (h : Hist s) : (n : ℕ) → Prefix s n → Hist s
  | 0,_ => h
  | n+1,u => u ⟨n+1,mem_Iic.mpr le_rfl⟩ ::
      record h n (frestrictLe₂ (π:=fun _ => Pair s) (Nat.le_succ n) u)

lemma record_chart (h : Hist s) (n : ℕ) : Chart (record h n) := by
  induction n with
  | zero => exact .const h
  | succ n ih =>
    have m : Measurable (fun u : Prefix s (n+1) => u ⟨n+1,mem_Iic.mpr le_rfl⟩) :=
      measurable_pi_apply _
    exact .cons (ih.pull (measurable_frestrictLe₂ (X:=fun _ => Pair s) (Nat.le_succ n))) m.fst m.snd

def takePlay (s : Menu) (n : ℕ) : Play s → Prefix s n :=
  frestrictLe (π:=fun _ => Pair s) n

lemma measurable_takePlay (s : Menu) (n : ℕ) : Measurable (takePlay s n) :=
  measurable_frestrictLe n

def past (h : Hist s) (n : ℕ) (ω : Play s) := record h n (takePlay s n ω)

lemma past_zero (h : Hist s) (ω : Play s) : past h 0 ω = h := rfl

lemma past_step (h : Hist s) (n : ℕ) (ω : Play s) :
    past h (n+1) ω = ω (n+1) :: past h n ω := rfl

lemma past_chart (h : Hist s) (n : ℕ) : Chart (past h n) :=
  (record_chart h n).pull (measurable_takePlay s n)

def move {A : Type} [MeasurableSpace A] (X : Strategy s A) (h : Hist s) (n : ℕ) :
    Kernel (Prefix s n) A :=
  ⟨fun u => X.law (record h n u),X.adapted (record_chart h n)⟩

instance {A : Type} [MeasurableSpace A] (X : Strategy s A) (h : Hist s) (n : ℕ) :
    IsMarkovKernel (move X h n) := ⟨fun u => X.prob (record h n u)⟩

variable (X : Row s) (Y : Column s) (h : Hist s)

def moves (n : ℕ) : Kernel (Prefix s n) (Pair s) := move X h n ×ₖ move Y h n

instance markov (n : ℕ) : IsMarkovKernel (moves X Y h n) := by
  unfold moves
  infer_instance

lemma moves_eq (n : ℕ) (u : Prefix s n) :
    moves X Y h n u = (X.law (record h n u)).prod (Y.law (record h n u)) :=
  Kernel.prod_apply (move X h n) (move Y h n) u

def law : Measure (Play s) :=
  Kernel.trajMeasure (X:=fun _ => Pair s) (Measure.dirac (false,L s)) (moves X Y h)

instance prob : IsProbabilityMeasure (law X Y h) := by
  unfold law
  infer_instance

instance prefix_prob (n : ℕ) : IsProbabilityMeasure ((law X Y h).map (takePlay s n)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_takePlay s n).aemeasurable).mpr inferInstance

/-- The actual joint distribution of the prefix and the subsequent move
uses the product of the players' two kernels at the recorded history. -/
theorem step_law (n : ℕ) :
    (law X Y h).map (fun ω => (takePlay s n ω,ω (n+1))) =
      (law X Y h).map (takePlay s n) ⊗ₘ moves X Y h n :=
  (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X:=fun _ => Pair s) (κ:=moves X Y h) (μ₀:=Measure.dirac (false,L s)) (a:=n)).symm

#print axioms moves_eq
#print axioms step_law
end BorelCompetition.Streams
