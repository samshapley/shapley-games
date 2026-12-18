module
public import Shapley.Cooperation.Transfer
public import Shapley.Cooperation.Construction

@[expose] public section
open MeasureTheory
noncomputable section
namespace BorelCompetition.Binary
open Competition.Recall (Policy Cell last TL TR BL BR Start Works Memory PureMemory ceiling)

/-!
# One-period recall using unrestricted behavioral deviations

No dependence on any date or on actions before the most recent pair
is allowed in the equilibrium prescriptions after the first round.
There is no corresponding restriction on a deviation. The initial
prescriptions are constrained by cooperation alone.
-/

variable {A : Type} [MeasurableSpace A]

def AfterRound (X : Strategy two A) : Prop :=
  ∀ (z : Bool × Col two) (h k : Hist two), X.law (z::h) = X.law (z::k)

lemma remember {X : Strategy two A} (h : Stationary X) : AfterRound X :=
  fun _ _ _ => h _ _ rfl

lemma restore (X : Strategy two A) (h : AfterRound X)
    (start : X.law [] = X.law [(false,L two)]) : Stationary X := by
  have next (l : Hist two) :
      X.law l = X.law (sample (recent l)) := by
    cases l with
    | nil => exact start
    | cons z l =>
      obtain ⟨x,y⟩ := z
      have eq : sample (recent ((x,y)::l)) = [(x,y)] := by
        rcases colMoves.both y with rfl|rfl <;>
          simp [sample,recent,Competition.Recall.representative,last,colMoves,L,
            Competition.Recall.right] <;> rfl
      rw [eq]
      exact h _ l []
  intro k l e
  rw [next k,next l,e]

lemma starts_iff (X Y : Policy) :
    OnPath (fromPolicy rowMoves X) (fromPolicy colMoves Y) ↔ Start X Y := by
  have path_last (n) : recent (path two n) = TL := by cases n <;> simp [recent,path,TL,L,last]
  have same (n) :
      ((fromPolicy rowMoves X).law (path two n) = Measure.dirac false ∧
        (fromPolicy colMoves Y).law (path two n) = Measure.dirac (L two)) ↔ Start X Y := by
    rw [policy_law,policy_law,path_last]
    exact ⟨fun ⟨a,b⟩ => ⟨(rowMoves.pure_low _).mp a,(colMoves.pure_low _).mp b⟩,
      fun s => ⟨(rowMoves.pure_low _).mpr s.x,(colMoves.pure_low _).mpr s.y⟩⟩
  exact ⟨fun h => (same 0).mp (h 0),fun h n => (same n).mpr h⟩

variable (g : Params)

def SustainablePair (X : Row two) (Y : Column two) : Prop :=
  AfterRound X ∧ AfterRound Y ∧ OnPath X Y ∧ Best (FI g Y) X ∧ Best (FII g X) Y

theorem reduces (X : Row two) (Y : Column two) :
    SustainablePair g X Y ↔ ∃ p q : Policy,
      fromPolicy rowMoves p = X ∧ fromPolicy colMoves q = Y ∧
        Start p q ∧ Works (parameters g) p q := by
  constructor
  · rintro ⟨rx,ry,s,b,c⟩
    have a := restore X rx ((s 0).1.trans (s 1).1.symm)
    have d := restore Y ry ((s 0).2.trans (s 1).2.symm)
    obtain ⟨p,rfl,_⟩ := (policies rowMoves X).mp a
    obtain ⟨q,rfl,_⟩ := (policies colMoves Y).mp d
    exact ⟨p,q,rfl,rfl,(starts_iff _ _).mp s,(works g p q).mp ⟨b,c⟩⟩
  rintro ⟨p,q,rfl,rfl,s,h⟩
  exact ⟨remember (stationary _ _),remember (stationary _ _),
    (starts_iff _ _).mpr s,(works g p q).mpr h⟩

def WithRecall : Prop := ∃ X Y, SustainablePair g X Y

def WithPureRecall : Prop :=
  ∃ X Y, SustainablePair g X Y ∧ Deterministic X ∧ Deterministic Y

lemma recall_iff : WithRecall g ↔ Memory (parameters g) := by
  constructor
  · rintro ⟨X,Y,h⟩
    obtain ⟨p,q,_,_,s,h⟩ := (reduces g _ _).mp h
    exact ⟨p,q,s,h⟩
  rintro ⟨p,q,s,h⟩
  exact ⟨_,_,(reduces g _ _).mpr ⟨p,q,rfl,rfl,s,h⟩⟩

lemma deterministic_iff : WithPureRecall g ↔ PureMemory (parameters g) := by
  constructor
  · rintro ⟨X,Y,h,a,b⟩
    obtain ⟨p,q,rfl,rfl,s,h⟩ := (reduces g _ _).mp h
    exact ⟨p,q,s,(pure _ _).mp a,(pure _ _).mp b,h⟩
  rintro ⟨p,q,s,a,b,h⟩
  exact ⟨_,_,(reduces g _ _).mpr ⟨p,q,rfl,rfl,s,h⟩,(pure _ _).mpr a,(pure _ _).mpr b⟩

/-- The two boundaries in exactly the kernel model of the companion note. -/
theorem boundary :
    WithRecall g ↔ (1+g.a ≤ g.a*g.p ∧ g.c ≤ g.b/(1-g.b)) ∨
      (1 ≤ g.a*g.p ∧ g.c ≤ ceiling g.b) :=
  (recall_iff g).trans (Competition.Recall.boundary _)

theorem pure_boundary : WithPureRecall g ↔ 1+g.a ≤ g.a*g.p ∧ g.c ≤ g.b/(1-g.b) :=
  (deterministic_iff g).trans (Competition.Recall.pure_boundary _)

theorem must_mix {X : Row two} {Y : Column two} (h : SustainablePair g X Y)
    (hp : g.a*g.p < 1+g.a) (l : Hist two) :
    let law := X.law ((true,colMoves.hi)::l)
    0 < law.real {true} ∧ law.real {true} < 1 := by
  obtain ⟨p,q,rfl,rfl,s,w⟩ := (reduces g _ _).mp h
  have a := (Competition.Recall.strip (parameters g) s w hp).1
  have e : recent ((true,colMoves.hi)::l) = BR := by
    simp [recent,last,colMoves,Competition.Recall.right,BR]
  change 0 < ((fromPolicy rowMoves p).law _).real {rowMoves.hi} ∧
    ((fromPolicy rowMoves p).law _).real {rowMoves.hi} < 1
  rw [policy_law,e,rowMoves.high]
  exact a

#print axioms reduces
#print axioms boundary
#print axioms pure_boundary
#print axioms must_mix
end BorelCompetition.Binary
