module
public import Shapley.Cooperation.Recall
public import Shapley.Cooperation.Threshold

@[expose] public section
noncomputable section
namespace Competition.Recall

/-!
# Why there is an additional restriction with one period of recall

In the strip 1 ≤ αp < 1+α, R must be played with positive probability
after both BL and BR. At BR the probability of B is strictly between zero
and one. Its incentive inequalities imply the cost ceiling.
-/

variable (g : Params)
variable {X Y : Policy} {u w : Values}

lemma between {q a b z : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (e : z = mix q a b)
    (ha : a < z) : z ≤ b := by
  by_contra! h
  unfold mix at e
  by_cases hq' : q = 0
  · rw [hq'] at e
    linarith
  have p := lt_of_le_of_ne hq.1 (Ne.symm hq')
  linarith [mul_lt_mul_of_pos_left h p,
    mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hq.2)]

lemma base_values (s : Start X Y) (h : Local g X Y u w) :
    u TL = 0 ∧ w TL = rent g.b ∧ 1+g.a*u BL ≤ 0 := by
  obtain ⟨a,b⟩ := h TL
  rw [s.x,s.y] at a b
  have e := a.unused
  have f := b.unused
  have l := a.high
  simp only [rowT,rowB,colL,mix_zero] at e f l
  have he : u TL = 0 := by
    have ep : (1-g.a)*u TL = 0 := by linarith
    exact (mul_eq_zero.mp ep).resolve_left (sub_pos.mpr g.a1).ne'
  have hf : w TL = rent g.b := by
    apply mul_left_cancel₀ (sub_pos.mpr g.b1).ne'
    linarith [rent_eq g.b1]
  exact ⟨he,hf,by linarith⟩

lemma forced_column (h : Local g X Y u w) (h0 : u TL = 0)
    (i : Cell) (hi : u i < 0) : 0 < (Y i).val := by
  apply lt_of_le_of_ne (Y i).property.1
  intro e
  have a := (h i).1.low
  rw [← e,rowT,mix_zero,h0,mul_zero] at a
  exact hi.not_ge a

lemma forced_row (h : Local g X Y u w) (hw : w TL = rent g.b)
    (bound : ∀ i, 0 ≤ w i ∧ w i ≤ rent g.b)
    (i : Cell) (hi : 0 < (Y i).val) : 0 < (X i).val := by
  apply lt_of_le_of_ne (X i).property.1
  intro e
  have a := (h i).2.low
  have b := (h i).2.used hi (Y i).property.2
  rw [← e,colL,mix_zero] at a
  rw [← e,colR,mix_zero] at b
  linarith [mul_le_mul_of_nonneg_left ((bound TR).2.trans_eq hw.symm) g.b0.le,g.c0]

lemma forced (s : Start X Y) (h : Local g X Y u w)
    (bound : ∀ i, 0 ≤ w i ∧ w i ≤ rent g.b) (hp : g.a*g.p < 1+g.a) :
    0 < (Y BL).val ∧ 0 < (Y BR).val := by
  obtain ⟨hu,hw,a⟩ := base_values g s h
  have hu' : u BL < 0 := by
    by_contra! bad
    linarith [mul_nonneg g.a0.le bad]
  have p := forced_column g h hu BL hu'
  have q := forced_row g h hw bound BL p
  have e := (h BL).1.used q (X BL).property.2
  unfold rowB at e
  have small : u BL < 1+g.a*u BL := by
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr g.a1) hu']
  have big : 1-g.p+g.a*u BR ≤ u BL := by
    by_contra! bad
    unfold mix at e
    linarith [mul_lt_mul_of_pos_left bad p,
      mul_le_mul_of_nonneg_left small.le (sub_nonneg.mpr (Y BL).property.2)]
  refine ⟨p,forced_column g h hu BR ?_⟩
  by_contra! bad
  have hh : 1-g.p ≤ u BL := by linarith [mul_nonneg g.a0.le bad]
  linarith [mul_le_mul_of_nonneg_left hh g.a0.le]

/-- Values in a column mixing calculation. Here t is the payoff at TR,
z the payoff at BR, both including
continuation. The actual values at BL and BR are u and v. -/
lemma column_bound {u v t z : ℝ} {p q : Chance}
    (hv : 0 ≤ v)
    (ht : t ≤ rent g.b-g.c) (ez : z = -g.c+g.b*v)
    (eu : u = mix p.val t z) (ev : v = mix q.val t z)
    (lv : mix q.val (rent g.b) (g.b*u) ≤ v) :
    q.val < 1 ∧ g.c ≤ ceiling g.b := by
  have htv : z < v := by
    linarith [mul_nonneg (sub_nonneg.mpr g.b1.le) hv,g.c0]
  have q1 : q.val < 1 := by
    apply lt_of_le_of_ne q.property.2
    intro e
    rw [e,mix_one] at ev
    exact htv.ne ev.symm
  have ht' : v ≤ t := by
    apply between (q := 1-q.val) (Set.mem_Icc.mpr
      ⟨sub_nonneg.mpr q.property.2,by linarith [q.property.1]⟩) _ htv
    simpa only [mix,sub_sub_cancel] using (show v = (1-q.val)*t+q.val*z by
      rw [add_comm]; exact ev)
  have hzu : z ≤ u := by
    unfold mix at eu
    linarith [mul_le_mul_of_nonneg_left (htv.le.trans ht') (sub_nonneg.mpr p.property.2)]
  have cmp : (1-q.val)*g.c ≤ q.val*((1-g.b)*z) := by
    have tq := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr q.property.2)
    have uz := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzu g.b0.le) q.property.1
    unfold mix at lv ev
    linarith
  have hz : 0 < z := by
    by_contra! bad
    linarith [mul_pos (sub_pos.mpr q1) g.c0,
      mul_nonpos_of_nonneg_of_nonpos q.property.1
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr g.b1.le) bad)]
  have hq : g.c ≤ q.val*weight g z := by unfold weight; linarith
  have hH : (1-g.b)*rent g.b = 1 := by linarith [rent_eq g.b1]
  have dw : 0 < weight g z := add_pos g.c0 (mul_pos (sub_pos.mpr g.b1) hz)
  have low : weight g z*v ≤ z*(1+g.b*g.c) := by
    have a : v ≤ q.val*z+(1-q.val)*(rent g.b-g.c) := by
      unfold mix at ev
      linarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr q.property.2)]
    have b := mul_le_mul_of_nonneg_left a dw.le
    have c := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr ((htv.le.trans ht').trans ht))
    have d := congrArg (fun v : ℝ => z*v) hH
    unfold weight at b c ⊢
    linarith only [b,c,d]
  refine ⟨q1,upper g hz ?_⟩
  unfold slack
  rw [show z+g.c = g.b*v by linarith]
  linarith [mul_le_mul_of_nonneg_left low g.b0.le]

/-- In the lower strip, memory one forces mixing by the row player,
and gives a strictly smaller ceiling on the cost of R. -/
lemma strip (s : Start X Y) (h : Works g X Y) (hp : g.a*g.p < 1+g.a) :
    (0 < (X BR).val ∧ (X BR).val < 1) ∧ g.c ≤ ceiling g.b := by
  obtain ⟨u,w,localOk,bound⟩ := necessary_local g h
  obtain ⟨_,hw,_⟩ := base_values g s localOk
  obtain ⟨p,q⟩ := forced g s localOk bound hp
  have hq := forced_row g localOk hw bound BR q
  have eu := (localOk BL).2.used p (Y BL).property.2
  have ev := (localOk BR).2.used q (Y BR).property.2
  have lv := (localOk BR).2.low
  simp only [colL,hw,rent_eq g.b1] at lv
  have hi : 1-g.c+g.b*w TR ≤ rent g.b-g.c := by
    linarith [mul_le_mul_of_nonneg_left (bound TR).2 g.b0.le,rent_eq g.b1]
  have res := column_bound g (p := X BL) (q := X BR) (bound BR).1
    hi (show -g.c+g.b*w BR = -g.c+g.b*w BR from rfl) eu ev lv
  exact ⟨⟨hq,res.1⟩,res.2⟩

theorem necessary_pure (h : PureMemory g) :
    1+g.a ≤ g.a*g.p ∧ g.c ≤ g.b/(1-g.b) := by
  obtain ⟨X,Y,s,p,_,ok⟩ := h
  refine ⟨?_,(unrestricted g ⟨X,Y,s,ok⟩).2⟩
  by_contra! bad
  obtain ⟨a,b⟩ := (strip g s ok bad).1
  exact (p BR).elim a.ne' b.ne

theorem necessary_memory (h : Memory g) :
    (1+g.a ≤ g.a*g.p ∧ g.c ≤ g.b/(1-g.b)) ∨
    (1 ≤ g.a*g.p ∧ g.c ≤ ceiling g.b) := by
  obtain ⟨l,k⟩ := unrestricted g h
  rcases le_or_gt (1+g.a) (g.a*g.p) with hp|hp
  · exact Or.inl ⟨hp,k⟩
  · obtain ⟨X,Y,s,ok⟩ := h
    exact Or.inr ⟨l,(strip g s ok hp).2⟩

#print axioms strip
#print axioms necessary_pure
#print axioms necessary_memory
end Competition.Recall
