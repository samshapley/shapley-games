module
public import Shapley.Cooperation.Necessity

@[expose] public section
noncomputable section
namespace Competition.Recall

/-!
# Attainment and the exact one-period recall boundary

After TL or TR use TL. After BL use BR. Only after BR can there be
randomization. Allow the two players to have different discount factors.
-/

def zero : Chance := ⟨0,le_rfl,zero_le_one⟩
def one : Chance := ⟨1,zero_le_one,le_rfl⟩

def table {A : Type} (a b c : A) : Cell → A
  | (false,_) => a
  | (true,false) => b
  | (true,true) => c

def rule (p : Chance) := table zero one p

lemma starts (p q : Chance) : Start (rule p) (rule q) := ⟨rfl,rfl⟩

lemma deterministic : Pure (rule zero) := by
  rintro ⟨x,y⟩
  cases x <;> cases y <;> simp [rule,table,zero,one]

variable (g : Params)

/-- Let V and W be the row and column values at BR. At BL play BR once
and then continue with those values. -/
lemma attain (q r : Chance) (z w : ℝ)
    (hz : 0 ≤ z) (ez : z = -g.c+g.b*w)
    (a : 1+g.a*(1-g.p+g.a*(-g.p*r.val)) ≤ 0)
    (b : -g.p ≤ 1-g.p+g.a*(-g.p*r.val))
    (atBR : BestCoin q.val (-g.p*r.val)
      (mix r.val (1+g.a*(1-g.p+g.a*(-g.p*r.val))) (1-g.p+g.a*(-g.p*r.val))) (-g.p*r.val))
    (btBR : BestCoin r.val (mix q.val (rent g.b) (g.b*z))
      (mix q.val (rent g.b-g.c) z) w) :
    Works g (rule q) (rule r) := by
  let u := table 0 (1-g.p+g.a*(-g.p*r.val)) (-g.p*r.val)
  let v := table (rent g.b) z w
  have er : 1-g.c+g.b*rent g.b = rent g.b-g.c := by linarith [rent_eq g.b1]
  have et : mix r.val 0 (-g.p) = -g.p*r.val := by unfold mix; ring
  have base : BestCoin 0 0 (1+g.a*(1-g.p+g.a*(-g.p*r.val))) 0 :=
    ⟨le_rfl,a,mix_zero _ _⟩
  have joint : BestCoin 0 (rent g.b) (rent g.b-g.c) (rent g.b) :=
    ⟨le_rfl,by linarith [g.c0],mix_zero _ _⟩
  have punish : BestCoin 1 (-g.p) (1-g.p+g.a*(-g.p*r.val)) (1-g.p+g.a*(-g.p*r.val)) :=
    ⟨b,le_rfl,mix_one _ _⟩
  have pay : BestCoin 1 (g.b*z) z z :=
    ⟨by linarith [mul_nonneg (sub_nonneg.mpr g.b1.le) hz],le_rfl,mix_one _ _⟩
  apply sufficient_local g (u := u) (w := v)
  rintro ⟨x,y⟩
  cases x <;> cases y <;>
    simp only [u,v,rowT,rowB,colL,colR,rule,TL,TR,BL,BR,table,zero,one,
      mul_zero,add_zero,mix_zero,mix_one,et,er,rent_eq g.b1,← ez]
  · exact ⟨base,joint⟩
  · exact ⟨base,joint⟩
  · exact ⟨punish,pay⟩
  · exact ⟨atBR,btBR⟩

lemma pure_works (hp : 1+g.a ≤ g.a*g.p) (hc : g.c ≤ g.b/(1-g.b)) :
    Works g (rule zero) (rule zero) := by
  let z := -g.c+g.b*rent g.b
  have e : g.b/(1-g.b) = g.b*rent g.b := by unfold rent; ring
  have hz : 0 ≤ z := by unfold z; linarith
  apply attain g zero zero z (rent g.b) hz rfl
  · simp only [zero,mul_zero,add_zero]; linarith
  · simp only [zero,mul_zero,add_zero]; linarith
  · simp only [zero,mul_zero,add_zero,mix_zero]
    exact ⟨le_rfl,by linarith,mix_zero _ _⟩
  · simp only [zero,mix_zero]
    exact ⟨le_rfl,by linarith [g.c0],mix_zero _ _⟩

lemma mixed_works (hp : 1 ≤ g.a*g.p) (lp : g.a*g.p ≤ 1+g.a)
    (hc : g.c ≤ ceiling g.b) :
    ∃ q r, Works g (rule q) (rule r) := by
  obtain ⟨q,z,w,hq,hz,ez,hl,hr⟩ := column_solution g hc
  obtain ⟨r,hr',a,b,k⟩ := row_solution g hp lp
  refine ⟨⟨q,hq⟩,⟨r,hr'⟩,attain g _ _ z w hz ez a b ?_ ?_⟩
  · change BestCoin q (-g.p*r) (mix r (1+g.a*(1-g.p+g.a*(-g.p*r)))
      (1-g.p+g.a*(-g.p*r))) (-g.p*r)
    unfold mix
    rw [k]
    exact ⟨le_rfl,le_rfl,by unfold mix; ring⟩
  · change BestCoin r (mix q (rent g.b) (g.b*z)) (mix q (rent g.b-g.c) z) w
    unfold mix
    rw [hl,hr]
    exact ⟨le_rfl,le_rfl,by unfold mix; ring⟩

theorem pure_boundary :
    PureMemory g ↔ 1+g.a ≤ g.a*g.p ∧ g.c ≤ g.b/(1-g.b) := by
  refine ⟨necessary_pure g,?_⟩
  rintro ⟨hp,hc⟩
  exact ⟨_,_,starts zero zero,deterministic,deterministic,pure_works g hp hc⟩

/-- Exact condition for sustaining TL with stationary last-pair strategies
and unrestricted unilateral deviations. -/
theorem boundary :
    Memory g ↔ (1+g.a ≤ g.a*g.p ∧ g.c ≤ g.b/(1-g.b)) ∨
      (1 ≤ g.a*g.p ∧ g.c ≤ ceiling g.b) := by
  refine ⟨necessary_memory g,?_⟩
  rintro (⟨hp,hc⟩ | ⟨hp,hc⟩)
  · exact ⟨_,_,starts zero zero,pure_works g hp hc⟩
  · rcases le_total (g.a*g.p) (1+g.a) with lp|lp
    · obtain ⟨q,r,h⟩ := mixed_works g hp lp hc
      exact ⟨_,_,starts q r,h⟩
    · exact ⟨_,_,starts zero zero,pure_works g lp (hc.trans (ceiling_lt g).le)⟩

#print axioms pure_boundary
#print axioms boundary
end Competition.Recall
