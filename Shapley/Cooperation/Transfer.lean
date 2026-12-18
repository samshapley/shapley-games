module
public import Shapley.Cooperation.Coins

@[expose] public section
open MeasureTheory
noncomputable section
namespace BorelCompetition.Binary
open Competition (Lot)
open Competition.Recall (Policy Chance Cell last)

/-!
# The same full-history deviation test in both models

The action sets and histories of the two binary formulations agree.
Changing the representation of each random move preserves the Bellman
operator exactly. This permits comparison with unrestricted infinite
deviations via the direct discounted-limit criterion.
-/

def parameters (g : Params) : Competition.Params :=
  ⟨g.a,g.b,g.p,g.c,g.a0,g.a1,g.b0,g.b1,g.p0,g.c0⟩

abbrev MovesAt (A : Type) := Hist two → Lot A

variable {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A]

theorem optimal_iff (m : Moves A) (T : Strategy two A → Op two) (t : MovesAt A → Op two)
    {d : ℝ} (h : 0 < d) (u : d < 1)
    (hd : ∀ X, Disc d (T X)) (ht : ∀ X, Competition.Disc d (t X))
    (agree : ∀ X, T (m.convertLot X) = t X) (X : MovesAt A) (v : Val two) :
    Optimal T (m.convertLot X) v ↔ Competition.Optimal t X v := by
  constructor
  · intro a
    have fix : ∀ k, t X v k = v k := by rw [←agree]; exact a.recurs
    refine ⟨a.bounded.2,fix,(Competition.deviation_iff h u ht a.bounded.2 fix).mpr ?_⟩
    intro Z k
    rw [←agree]
    exact (deviation_iff h u hd a.bounded a.recurs).mp a.best _ k
  intro a
  have b : Reg v := ⟨all_adapted _,a.bounded⟩
  have fix : ∀ k, T (m.convertLot X) v k = v k := by rw [agree]; exact a.recurs
  refine ⟨b,fix,(deviation_iff h u hd b fix).mpr ?_⟩
  intro Z k
  obtain ⟨z,rfl⟩ := m.all_strategies Z
  rw [agree]
  exact (Competition.deviation_iff h u ht a.bounded a.recurs).mp a.best _ k

theorem step_eq (d : ℝ) (u : Reward two) (X : MovesAt Bool) (Y : MovesAt (Col two)) :
    step d u (rowMoves.convertLot X) (colMoves.convertLot Y) =
      Competition.step (s:=Competition.two) d u.u X Y := by
  funext v k
  rw [step,colMoves.integral_eq]
  unfold Competition.step
  apply congrArg (Y k).E
  funext y
  exact rowMoves.integral_eq X k (fun x => u.u x y + d*v ((x,y)::k))

variable (g : Params)

theorem row_best (X : MovesAt Bool) (Y : MovesAt (Col two)) :
    Best (FI g (colMoves.convertLot Y)) (rowMoves.convertLot X) ↔
      ∃ v, Competition.Optimal (Competition.FI (parameters g) (s:=Competition.two) Y) X v := by
  rw [best_iff g.a0 g.a1 (discI g _) (localI g _)]
  apply exists_congr
  intro v
  exact optimal_iff rowMoves _ _ g.a0 g.a1 (discI g _) (Competition.discI (parameters g) (s:=Competition.two) Y)
    (fun Z => step_eq _ (uI g two) Z Y) X v

theorem col_best (X : MovesAt Bool) (Y : MovesAt (Col two)) :
    Best (FII g (rowMoves.convertLot X)) (colMoves.convertLot Y) ↔
      ∃ w, Competition.Optimal (Competition.FII (parameters g) (s:=Competition.two) X) Y w := by
  rw [best_iff g.b0 g.b1 (discII g _) (localII g _)]
  apply exists_congr
  intro w
  exact optimal_iff colMoves _ _ g.b0 g.b1 (discII g _) (Competition.discII (parameters g) (s:=Competition.two) X)
    (fun Z => step_eq _ (uII g two) X Z) Y w

-- The lottery and kernel models have the same binary actions. These
-- aliases keep the history index explicit in comparisons of laws.
abbrev recent (h : Hist two) : Cell := last h
abbrev sample (s : Cell) : Hist two := Competition.Recall.representative s
lemma recent_sample (s : Cell) : recent (sample s) = s := Competition.Recall.rep s

/-- Equality in law whenever the most recent observed pair agrees.
The initial state is identified with TL. -/
def Stationary (X : Strategy two A) : Prop :=
  ∀ h k, recent h = recent k → X.law h = X.law k

def Deterministic (X : Strategy two A) : Prop := ∀ h, ∃ a, X.law h = Measure.dirac a

def fromPolicy (m : Moves A) (p : Policy) : Strategy two A :=
  m.convertLot (fun h => Competition.Recall.toss (p (recent h)) m.lo m.hi)

omit [MeasurableSingletonClass A] in
lemma policy_law (m : Moves A) (p : Policy) (h : Hist two) :
    (fromPolicy m p).law h = m.coin (p (recent h)) := by
  simp only [fromPolicy,Moves.convertLot,m.toss_chance]

omit [MeasurableSingletonClass A] in
lemma stationary (m : Moves A) (p : Policy) : Stationary (fromPolicy m p) := by
  intro h k e
  rw [policy_law,policy_law,e]

theorem policies (m : Moves A) (X : Strategy two A) :
    Stationary X ↔ ∃! p, fromPolicy m p = X := by
  constructor
  · intro h
    let p : Policy := fun s => m.bias (X.law (sample s))
    refine ⟨p,Moves.equal_strategy ?_,?_⟩
    · intro k
      rw [policy_law]
      exact (m.reconstruct _).trans (h _ k (recent_sample _))
    intro q hq
    funext s
    apply Subtype.ext
    have e : m.coin (q s) = X.law (sample s) := by
      have e := congrArg (fun Y : Strategy two A => Y.law (sample s)) hq
      simpa only [policy_law,recent_sample] using e
    exact (m.high _).symm.trans (congrArg (fun μ : Measure A => μ.real {m.hi}) e)
  rintro ⟨p,rfl,_⟩
  exact stationary m p

open Competition.Recall (Pure) in
theorem pure (m : Moves A) (p : Policy) :
    Deterministic (fromPolicy m p) ↔ Pure p := by
  constructor
  · intro h s
    obtain ⟨a,e⟩ := h (sample s)
    rw [policy_law,recent_sample] at e
    rcases m.both a with rfl|rfl
    · exact Or.inl ((m.pure_low _).mp e)
    · exact Or.inr ((m.pure_high _).mp e)
  intro h k
  rw [policy_law]
  rcases h (recent k) with z|z
  · exact ⟨m.lo,(m.pure_low _).mpr z⟩
  · exact ⟨m.hi,(m.pure_high _).mpr z⟩

theorem works (X Y : Policy) :
    Best (FI g (fromPolicy colMoves Y)) (fromPolicy rowMoves X) ∧
      Best (FII g (fromPolicy rowMoves X)) (fromPolicy colMoves Y) ↔
    Competition.Recall.Works (parameters g) X Y := by
  unfold fromPolicy
  rw [row_best,col_best]
  constructor
  · rintro ⟨⟨v,hv⟩,w,hw⟩
    exact ⟨v,w,hv,hw⟩
  · rintro ⟨v,w,hv,hw⟩
    exact ⟨⟨v,hv⟩,⟨w,hw⟩⟩

#print axioms optimal_iff
#print axioms policies
#print axioms works
end BorelCompetition.Binary
