module
public import Shapley.Cooperation.Stationary

@[expose] public section
open MeasureTheory
noncomputable section
namespace BorelCompetition.Binary
open Competition.Recall (Policy Chance Works Start Local Values BestCoin mix table rule
  TL TR BL BR rowT rowB colL colR lift last ceiling denominator)

/-!
# The example on the exact mixed boundary

Every displayed continuation value is checked at every history against
the infinite-horizon payoff. Both players' two pure choices tie at BR.
-/

variable (g : Params)

/-- Read a four-state certificate directly as a pair of limiting payoffs. -/
theorem values {X Y : Policy} {u w : Values}
    (h : Local (parameters g) X Y u w) :
    (∀ l, payoff (FI g (fromPolicy colMoves Y) (fromPolicy rowMoves X)) l = u (last l)) ∧
    (∀ l, payoff (FII g (fromPolicy rowMoves X) (fromPolicy colMoves Y)) l = w (last l)) := by
  have a : ∀ k, FI g (fromPolicy colMoves Y) (fromPolicy rowMoves X) (lift u) k = lift u k := by
    intro k
    unfold FI fromPolicy
    rw [step_eq]
    exact (Competition.Recall.recI (parameters g) X Y u k).trans (h (last k)).1.value
  have b : ∀ k, FII g (fromPolicy rowMoves X) (fromPolicy colMoves Y) (lift w) k = lift w k := by
    intro k
    unfold FII fromPolicy
    rw [step_eq]
    exact (Competition.Recall.recII (parameters g) X Y w k).trans (h (last k)).2.value
  have reg (v : Values) : Reg (s:=two) (lift v) :=
    ⟨all_adapted _,Competition.Recall.bdd_lift v⟩
  constructor
  · intro k
    exact tendsto_nhds_unique (payoff_limit g.a1 (discI g _ _) k)
      (converges g.a0 g.a1 (discI g _ _) (reg u) a k)
  intro k
  exact tendsto_nhds_unique (payoff_limit g.b1 (discII g _ _) k)
    (converges g.b0 g.b1 (discII g _ _) (reg w) b k)

namespace Example

def exampleGame : Params :=
  ⟨1/2,3/4,20/7,4/9,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

def q : Chance := ⟨2/3,by norm_num,by norm_num⟩
def r : Chance := ⟨1/2,by norm_num,by norm_num⟩
def U : Values := table 0 (-18/7) (-10/7)
def W : Values := table 4 (8/9) (16/9)
def X := fromPolicy rowMoves (rule q)
def Y := fromPolicy colMoves (rule r)

lemma checked : Local (parameters exampleGame) (rule q) (rule r) U W := by
  rintro ⟨i,j⟩
  cases i <;> cases j <;> constructor <;> constructor <;>
    norm_num [rowT,rowB,colL,colR,U,W,table,rule,q,r,Competition.Recall.zero,
      Competition.Recall.one,mix,parameters,exampleGame,TL,TR,BL,BR]

theorem indifferent :
    rowT (parameters exampleGame) U r.val = rowB (parameters exampleGame) U r.val ∧
    colL (parameters exampleGame) W q.val = colR (parameters exampleGame) W q.val := by
  norm_num [rowT,rowB,colL,colR,U,W,table,q,r,mix,parameters,exampleGame,TL,TR,BL,BR]

theorem at_boundary :
    SustainablePair exampleGame X Y ∧ ¬ WithPureRecall exampleGame ∧
    (∀ l, payoff (FI exampleGame Y X) l = U (last l)) ∧
    (∀ l, payoff (FII exampleGame X Y) l = W (last l)) := by
  refine ⟨(reduces exampleGame X Y).mpr ⟨_,_,rfl,rfl,Competition.Recall.starts q r,
    Competition.Recall.sufficient_local _ checked⟩,?_,values _ checked⟩
  rw [pure_boundary]
  norm_num [exampleGame]

lemma cost : ceiling (3/4) = 4/9 := by
  have e : Real.sqrt (1/4) = 1/2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  norm_num [ceiling,denominator,e]

theorem exact_cost (ha : g.a = 1/2) (hb : g.b = 3/4) (hp : g.p = 20/7) :
    WithRecall g ↔ g.c ≤ 4/9 := by
  rw [boundary,ha,hb,hp,cost]
  norm_num

#print axioms indifferent
#print axioms at_boundary
#print axioms exact_cost
end Example
end BorelCompetition.Binary
