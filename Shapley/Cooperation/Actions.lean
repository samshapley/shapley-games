module
public import Shapley.Cooperation.Repeated
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section
open MeasureTheory Filter Topology
noncomputable section
namespace BorelCompetition

/-!
# Actual strategy payoffs and tests at the boundary

We exhibit the entire permanent deviation when the intersection is
empty and the complete payoff functions for the three-state profile
when an admissible action exists. Taking the closure of the menu can
change the answer.
-/

variable (g : Params) {s : Menu}

theorem strategy_values (m : Col s) (hp : 1 ≤ g.a*g.p*m.val)
    (hc : g.c*m.val ≤ g.b*rent g.b) :
    OnPath (playI m) (playII m) ∧
    Best (FI g (playII m)) (playI m) ∧ Best (FII g (playI m)) (playII m) ∧
    (∀ h, payoff (FI g (playII m) (playI m)) h = valueI g m (state m h)) ∧
    (∀ h, payoff (FII g (playI m) (playII m)) h = valueII g m (state m h)) := by
  obtain ⟨x,y,pathOk⟩ := prescribed g m hp hc
  refine ⟨pathOk,(best_iff g.a0 g.a1 (discI g _) (localI g _) _).mpr ⟨_,x⟩,
    (best_iff g.b0 g.b1 (discII g _) (localII g _) _).mpr ⟨_,y⟩,?_,?_⟩
  · intro h
    exact tendsto_nhds_unique (payoff_limit g.a1 (discI g _ _) h)
      (converges g.a0 g.a1 (discI g _ _) x.bounded x.recurs h)
  intro h
  exact tendsto_nhds_unique (payoff_limit g.b1 (discII g _ _) h)
    (converges g.b0 g.b1 (discII g _ _) y.bounded y.recurs h)

theorem no_atom {X : Row s} {Y : Column s} (b : Best (FII g X) Y)
    (h : Hist s) (y : Col s) (bad : g.b*rent g.b < g.c*y.val) :
    Y.law h {y} = 0 := by
  obtain ⟨w,ok⟩ := (best_iff g.b0 g.b1 (discII g X) (localII g X) Y).mp b
  have h0 := ae_iff.mp (credible g ok h)
  apply measure_mono_null _ h0
  rintro z hz
  rw [Set.mem_singleton_iff] at hz
  subst z
  exact bad.not_ge

/-- Insufficient punishment makes the actual strategy of always playing
B strictly profitable, even with no uniform slack in the intensity cap. -/
theorem permanent {X : Row s} {Y : Column s} (b : Best (FII g X) Y)
    (start : Y.law [] = Measure.dirac (L s))
    (miss : ¬∃ y : Col s, 1 ≤ g.a*g.p*y.val ∧ g.c*y.val ≤ g.b*rent g.b) :
    0 < payoff (FI g Y (always true)) [] := by
  obtain ⟨w,hw⟩ := (best_iff g.b0 g.b1 (discII g X) (localII g X) Y).mp b
  let k := -(1/g.a)
  have hk : g.a*k = -1 := by
    unfold k
    rw [mul_neg,mul_one_div,div_self g.a0.ne']
  let B : Row s := always true
  let F := FI g Y B
  have d := discI g Y B
  have strict (h : Hist s) : k < F (fun _ => k) h := by
    apply strict_mean (intQ g.a (uI g s) B (rconst k) h Y)
    filter_upwards [credible g hw h] with y hy
    have lt : g.a*g.p*y.val < 1 := lt_of_not_ge (fun hge => miss ⟨y,hge,hy⟩)
    simp only [Q,B,always,pureMove,integral_dirac,uI,bit,ite_true,hk]
    apply lt_of_mul_lt_mul_left _ g.a0.le
    linarith
  have reg := reg_payoff g.a1 d
  have fix := payoff_recurs g.a1 d
  have lo := comparison g.a0 g.a1 d (rconst k) reg
    (fun h => (strict h).le) (fun h => (fix h).le)
  have next : k < payoff F [(true,L s)] := by
    have a := d.shift (rconst k) reg 0 (by simpa using lo) [(true,L s)]
    rw [mul_zero,add_zero,fix] at a
    exact (strict _).trans_le a
  change 0 < payoff F []
  have root : payoff F [] = 1 + g.a*payoff F [(true,L s)] := by
    conv_lhs => rw [←fix]
    change (∫ y, Q g.a (uI g s) B (payoff F) [] y ∂Y.law []) = _
    simp [start,Q,B,always,pureMove,uI,bit,L]
  linarith only [root,hk,mul_lt_mul_of_pos_left next g.a0]

def openEnd (a : ℝ) (ha : 0 < a) (hb : a ≤ 1) : Menu :=
  ⟨Set.Ico 0 a,⟨le_rfl,ha⟩,fun _ h => ⟨h.1,h.2.le.trans hb⟩⟩

def closedEnd (a : ℝ) (ha : 0 < a) (hb : a ≤ 1) : Menu :=
  ⟨Set.Icc 0 a,⟨le_rfl,ha.le⟩,fun _ h => ⟨h.1,h.2.trans hb⟩⟩

theorem endpoint {a : ℝ} (ha : 0 < a) (hb : a ≤ 1)
    (first : 1/(g.a*g.p) = a) (last : a ≤ g.b/(1-g.b)/g.c) :
    closure (openEnd a ha hb).actions = (closedEnd a ha hb).actions ∧
    ¬Cooperation g (openEnd a ha hb) ∧ Cooperation g (closedEnd a ha hb) := by
  refine ⟨closure_Ico ha.ne,?_,(criterion g _).mpr ⟨a,⟨ha.le,le_rfl⟩,first.le,last⟩⟩
  intro h
  obtain ⟨y,hy,lo,_⟩ := (criterion g _).mp h
  rw [first] at lo
  exact hy.2.not_ge lo

namespace Example

def params : Params :=
  ⟨3/4,3/4,100,200,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

def intensity : Col interval := ⟨14/1000,by constructor <;> norm_num⟩

def full : Col interval := ⟨1,zero_le_one,le_rfl⟩

theorem contrast :
    OnPath (playI intensity) (playII intensity) ∧
    Best (FI params (playII intensity)) (playI intensity) ∧
    Best (FII params (playI intensity)) (playII intensity) ∧
    ¬Cooperation params two ∧
    ∀ (X : Row interval) (Y : Column interval), Best (FII params X) Y →
      ∀ h, Y.law h {full} = 0 := by
  obtain ⟨a,b,c,_,_⟩ := strategy_values params intensity (by norm_num [params,intensity])
    (by norm_num [params,intensity,rent])
  refine ⟨a,b,c,?_,?_⟩
  · rw [binary_game]
    norm_num [params]
  intro X Y h k
  exact no_atom params h k full (by norm_num [params,full,rent])

end Example
#print axioms strategy_values
#print axioms permanent
#print axioms endpoint
#print axioms Example.contrast
end BorelCompetition
