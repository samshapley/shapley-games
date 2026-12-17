module
public import Shapley.Bonus.Orders
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace Bonus.Restricted

/-!
# Extending a rule from monotone games

A rule on the restricted domain is represented by an arbitrary total rule
whose values outside the domain are ignored. Every local test in the proof
uses two monotone games. The extension is unique under the bonus test.
-/

variable {P : Type} [Fintype P] [DecidableEq P]

def Increasing (v : Plan P) := Monotone (worth v)

def Test (F : Rule P) (v : Plan P) : Prop :=
  ∀ (T : Team P) (a : ℝ), 0 < a →
    Match (F.law v) (F.law (v+Pi.single T a))
      (fun x y => ∃ i : ↥T.val, y = x + Pi.single i.val a)

def Tests (F : Rule P) : Prop := ∀ v, Increasing v → Test F v

def Agrees (F G : Rule P) : Prop := ∀ v, Increasing v → F.law v = G.law v

lemma raised {v : Plan P} (hv : Increasing v) (T : Team P) {a : ℝ} (ha : 0 ≤ a) :
    Increasing (v + Pi.single T a) := by
  intro S U h
  rw [worth_add,worth_add,worth_single,worth_single]
  refine add_le_add (hv h) ?_
  by_cases e : T.val ⊆ S
  · simp [e,e.trans h]
  · simp only [ite_eq_right e]
    split <;> first | exact ha | exact le_rfl

def singleTeam (i : P) : Team P := ⟨{i},singleton_nonempty i⟩

def liftPlan (c : ℝ) : Plan P := ∑ i, Pi.single (singleTeam i) c

lemma lift_worth (c : ℝ) (S : Finset P) : worth (liftPlan c) S = S.card*c := by
  rw [liftPlan,worth_sum]
  simp only [worth_single,singleTeam,singleton_subset_iff,← sum_filter]
  simp

lemma lift_zero : (liftPlan 0 : Plan P) = 0 := by simp [liftPlan]

lemma lift_add (a b : ℝ) : (liftPlan (P := P) (a+b)) = liftPlan a + liftPlan b :=
  by simp [liftPlan,Pi.single_add,sum_add_distrib]

lemma positive_shift (v : Plan P) : ∃ c : ℝ, 0 < c ∧ Increasing (v + liftPlan c) := by
  let K := ∑ S : Finset P, |worth v S|
  have b (S : Finset P) : |worth v S| ≤ K :=
    single_le_sum (f := fun T => |worth v T|) (fun _ _ => abs_nonneg _) (mem_univ S)
  have k : 0 ≤ K := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨2*K+1,by linarith,?_⟩
  intro S T sub
  by_cases he : S = T
  · rw [he]
  have e : S ⊂ T := ssubset_of_subset_of_ne sub he
  have lc : (S.card : ℝ) + 1 ≤ T.card := by
    exact_mod_cast Nat.succ_le_of_lt (card_lt_card e)
  rw [worth_add,worth_add,lift_worth,lift_worth]
  linarith [mul_le_mul_of_nonneg_right lc (show 0 ≤ 2*K+1 by linarith),(abs_le.mp (b S)).2,(abs_le.mp (b T)).1]

lemma possible (v : Plan P) : ∃ c : ℝ, Increasing (v+liftPlan c) := by
  obtain ⟨c,_,hc⟩ := positive_shift v
  exact ⟨c,hc⟩

omit [Fintype P] [DecidableEq P] in
lemma shift_meas (z : Pay P) : Measurable (fun x : Pay P => x-z) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply i).sub measurable_const

variable {F : Rule P}

lemma single_step {v : Plan P} (h : Test F v) (i : P) {a : ℝ}
    (ha : 0 < a) :
    (F.law (v+Pi.single (singleTeam i) a)).map (fun y => y-Pi.single i a) = F.law v := by
  obtain ⟨Ω,inst,m,X,Y,hX,hY,hx,hy,ok⟩ := h (singleTeam i) a ha
  rw [← hy,Measure.map_map (shift_meas _) hY,← hx]
  apply Measure.map_congr
  filter_upwards [ok] with z hz
  obtain ⟨j,hj⟩ := hz
  have ej : j.val = i := mem_singleton.mp j.property
  simp only [Function.comp_apply,hj,ej,add_sub_cancel_right]

def Closed (D : Plan P → Prop) := ∀ {v}, D v → ∀ (T : Team P) {a : ℝ}, 0 ≤ a →
  D (v+Pi.single T a)

lemma along {D : Plan P → Prop} (h : ∀ v, D v → Test F v) (m : Closed D)
    {v : Plan P} (hv : D v) {a : ℝ} (ha : 0 < a)
    (s : Finset P) :
    D (v+∑ i ∈ s, Pi.single (singleTeam i) a) ∧
    (F.law (v+∑ i ∈ s, Pi.single (singleTeam i) a)).map
      (fun y => y-∑ i ∈ s, Pi.single i a) = F.law v := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,add_zero,sub_zero]
    exact ⟨hv,Measure.map_id⟩
  | @insert i s hi ih =>
    let d : Pay P := ∑ j ∈ s, Pi.single j a
    rw [sum_insert hi,sum_insert hi,add_comm (Pi.single (singleTeam i) a : Plan P),← add_assoc]
    refine ⟨m ih.1 _ ha.le,?_⟩
    have e : (fun y : Pay P => y - (Pi.single i a + d)) =
        (fun y : Pay P => y-d) ∘ (fun y : Pay P => y - Pi.single i a) := by
      funext y
      simp [sub_sub]
    rw [e,← Measure.map_map (shift_meas _) (shift_meas _),single_step (h _ ih.1) i ha]
    exact ih.2

lemma translation {D : Plan P → Prop} (h : ∀ v, D v → Test F v) (m : Closed D)
    {v : Plan P} (hv : D v) {a : ℝ} (ha : 0 < a) :
    (F.law (v+liftPlan a)).map (fun y => y-(fun _ => a)) = F.law v := by
  have e : (∑ i : P, (Pi.single i a : Pay P)) = fun _ => a := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← e]
  exact (along h m hv ha univ).2

def adjust (F : Rule P) (v : Plan P) (c : ℝ) :=
  (F.law (v+liftPlan c)).map (fun y => y-(fun _ => c))

lemma consistent (h : Tests F) (v : Plan P) {c d : ℝ}
    (hc : Increasing (v+liftPlan c)) (le : c < d) : adjust F v c = adjust F v d := by
  unfold adjust
  rw [← translation h (by intro w hw T a ha; exact raised hw T ha) hc (sub_pos.mpr le),Measure.map_map (shift_meas _) (shift_meas _),
    add_assoc,← lift_add,show c + (d - c) = d by ring]
  congr 1
  funext y
  simp only [Function.comp_apply,sub_sub]
  congr 1
  funext i
  simp

def extend (F : Rule P) : Rule P where
  law v := adjust F v (possible v).choose
  prob _v := (Measure.isProbabilityMeasure_map_iff
    (shift_meas _).aemeasurable).mpr (F.prob _)

lemma at_shift (h : Tests F) (v : Plan P) {c : ℝ} (hc : Increasing (v+liftPlan c)) :
    (extend F).law v = adjust F v c := by
  change adjust F v (possible v).choose = _
  rcases lt_trichotomy (possible v).choose c with e|e|e
  · exact consistent h v (possible v).choose_spec e
  · rw [e]
  · exact (consistent h v hc e).symm

lemma extends_rule (h : Tests F) : Agrees F (extend F) := by
  intro v hv
  have e : Increasing (v+liftPlan 0) := by simpa [lift_zero] using hv
  rw [at_shift h _ e]
  have z : (fun _ : P => (0:ℝ)) = (0 : Pay P) := rfl
  unfold adjust
  rw [lift_zero,add_zero,z]
  simpa only [sub_zero] using (Measure.map_id' (μ := F.law v)).symm

lemma local_rule (h : Tests F) : Local (extend F) := by
  intro v T a ha
  obtain ⟨c,hc⟩ := possible v
  have hc' : Increasing (v+Pi.single T a+liftPlan c) := by
    rw [add_right_comm]
    exact raised hc T ha.le
  rw [at_shift h _ hc,at_shift h _ hc']
  obtain ⟨Ω,inst,m,X,Y,hX,hY,hx,hy,ok⟩ := h _ hc T a ha
  let t : Pay P → Pay P := fun y => y-(fun _ => c)
  have hm : Measurable t := shift_meas _
  refine ⟨Ω,inst,m,t ∘ X,t ∘ Y,hm.comp hX,hm.comp hY,?_,?_,?_⟩
  · rw [← Measure.map_map hm hX,hx]
    rfl
  · rw [← Measure.map_map hm hY,hy,add_right_comm]
    rfl
  · filter_upwards [ok] with z hz
    obtain ⟨i,e⟩ := hz
    refine ⟨i,?_⟩
    simp only [Function.comp_apply,t,e]
    abel

omit [DecidableEq P] in
lemma rule_eq {A B : Rule P} (e : A.law = B.law) : A = B := by
  cases A
  cases B
  cases e
  rfl

/-- All the full-domain results on selectors and orders can be applied
to this extension. The arbitrary original values off the domain disappear. -/
theorem extension (h : Tests F) : ∃! G : Rule P, Local G ∧ Agrees F G := by
  refine ⟨extend F,⟨local_rule h,extends_rule h⟩,?_⟩
  rintro G ⟨lg,ag⟩
  have eq : G.law = (extend F).law := by
    funext v
    obtain ⟨c,hpos,hc⟩ := positive_shift v
    rw [at_shift h _ hc,adjust,ag _ hc]
    exact (translation (D := fun _ => True) (F := G) (fun w _ => lg w)
      (by intro _ _ _ _ _; trivial) (v := v) trivial hpos).symm
  exact rule_eq eq

lemma empty_game : Increasing (0 : Plan P) := by
  intro S T _
  simp [worth]

lemma quota_game (k : Rank P) : Increasing (quota k) := by
  intro S T h
  rw [worth_quota,worth_quota]
  have := card_le_card h
  split_ifs <;> norm_num
  omega

lemma pairs_game : Increasing (pairs : Plan P) := by
  intro S T h
  rw [worth_pairs,worth_pairs]
  exact_mod_cast Nat.choose_le_choose 2 (card_le_card h)

/-- Characterization when the local tests are performed only on monotone games. -/
theorem characterization (F : Rule P) :
    StartsZero F ∧ Tests F ∧ Voting F ∧ Symmetric F ↔ Agrees F (randomOrder P) := by
  constructor
  · rintro ⟨z,h,v,s⟩
    have ag := extends_rule h
    have eq : extend F = randomOrder P := by
      apply (Bonus.characterization _).mp
      refine ⟨?_,local_rule h,?_,?_⟩
      · exact (ag _ empty_game).symm.trans z
      · intro k
        rw [← ag _ (quota_game k)]
        exact v k
      · intro e E
        rw [← ag _ pairs_game]
        exact s e E
    rwa [eq] at ag
  · intro ag
    obtain ⟨z,h,v,s⟩ := (Bonus.characterization (randomOrder P)).mpr rfl
    refine ⟨(ag _ empty_game).trans z,?_,?_,?_⟩
    · intro w hw T a ha
      rw [ag _ hw,ag _ (raised hw T ha.le)]
      exact h w T a ha
    · intro k
      rw [ag _ (quota_game k)]
      exact v k
    · intro e E
      rw [ag _ pairs_game]
      exact s e E

#print axioms extension
#print axioms characterization
end Bonus.Restricted
