module
public import Shapley.Cooperation.Forever
public import Shapley.Cooperation.Returns
public import Shapley.Cooperation.Stationary

@[expose] public section
open MeasureTheory
noncomputable section
namespace BorelCompetition.Streams

/-!
# Equilibrium stated directly on the space of infinite plays

After each history compare each player's expected discounted series
with that obtained by changing the player's entire behavioral strategy.
In the binary recall restriction only equilibrium play is restricted.
-/

variable (g : Params) {s : Menu}

def Equilibrium (X : Row s) (Y : Column s) : Prop :=
  (∀ (Z : Row s) (h : Hist s), (∫ ω, total g.a (uI g s) ω ∂law Z Y h) ≤
    ∫ ω, total g.a (uI g s) ω ∂law X Y h) ∧
  (∀ (W : Column s) (h : Hist s), (∫ ω, total g.b (uII g s) ω ∂law X W h) ≤
    ∫ ω, total g.b (uII g s) ω ∂law X Y h)

theorem equilibrium_iff (X : Row s) (Y : Column s) :
    Equilibrium g X Y ↔ Best (FI g Y) X ∧ Best (FII g X) Y := by
  simp only [Equilibrium,return_eq _ _ _ _ g.a0 g.a1,return_eq _ _ _ _ g.b0 g.b1]
  rfl

def Sustainable (s : Menu) : Prop :=
  ∃ (X : Row s) (Y : Column s), Forever X Y ∧ Equilibrium g X Y

theorem agreement (s : Menu) : Sustainable g s ↔ Cooperation g s := by
  simp only [Sustainable,forever_iff,equilibrium_iff,Cooperation]

theorem menu (s : Menu) :
    Sustainable g s ↔ (s.actions ∩ Set.Icc (1/(g.a*g.p)) ((g.b/(1-g.b))/g.c)).Nonempty :=
  (agreement g s).trans (criterion g s)

theorem binary : Sustainable g two ↔ 1 ≤ g.a*g.p ∧ g.c ≤ g.b/(1-g.b) :=
  (agreement g two).trans (binary_game g)

theorem scaled : Sustainable g interval ↔
    1 ≤ g.a*g.p ∧ g.c/g.p ≤ g.a*g.b/(1-g.b) :=
  (agreement g interval).trans (scaled_game g)

open BorelCompetition.Binary

def MemoryPair (X : Row two) (Y : Column two) : Prop :=
  AfterRound X ∧ AfterRound Y ∧ Forever X Y ∧ Equilibrium g X Y

lemma memory_iff (X : Row two) (Y : Column two) :
    MemoryPair g X Y ↔ SustainablePair g X Y := by
  simp only [MemoryPair,SustainablePair,forever_iff,equilibrium_iff]

theorem mixed_recall :
    (∃ X Y, MemoryPair g X Y) ↔
      (1+g.a ≤ g.a*g.p ∧ g.c ≤ g.b/(1-g.b)) ∨
      (1 ≤ g.a*g.p ∧ g.c ≤ Competition.Recall.ceiling g.b) := by
  rw [←BorelCompetition.Binary.boundary]
  simp only [memory_iff,WithRecall]

theorem pure_recall :
    (∃ X Y, MemoryPair g X Y ∧ Deterministic X ∧ Deterministic Y) ↔
      1+g.a ≤ g.a*g.p ∧ g.c ≤ g.b/(1-g.b) := by
  rw [←BorelCompetition.Binary.pure_boundary]
  simp only [memory_iff,WithPureRecall]

#print axioms equilibrium_iff
#print axioms menu
#print axioms binary
#print axioms scaled
#print axioms mixed_recall
#print axioms pure_recall
end BorelCompetition.Streams
