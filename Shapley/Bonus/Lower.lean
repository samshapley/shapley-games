module
public import Shapley.Bonus.Modification
public import Shapley.Bonus.Stability
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

@[expose] public section
open MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section
namespace Bonus.Sharpness
variable {P : Type} [Fintype P] [DecidableEq P]

/-!
# Lower bound for the error in the characterization

Each of rR tickets carries the same probability, capped at 1/(rR).
An active ticket switches to the corresponding non-order selector.
An inactive ticket or the remaining probability selects an ordinary order.
Couple by drawing the same ticket and order in the two games.
-/

abbrev Branch (P : Type) [Fintype P] := Option (Ticket P)
abbrev Draw (P : Type) [Fintype P] := Branch P × Order P

def size (P : Type) [Fintype P] : ℝ≥0∞ := Fintype.card (Ticket P)

def total (P : Type) [Fintype P] (ε : ℝ≥0∞) := min 1 (size P * ε)

def unit (P : Type) [Fintype P] (ε : ℝ≥0∞) := min (size P)⁻¹ ε

def mass (ε : ℝ≥0∞) : Branch P → ℝ≥0∞
  | none => 1 - total P ε
  | some _ => unit P ε

def weight (ε : ℝ≥0∞) (a : Draw P) := mass ε a.1 * uniform P

variable (h : 8 ≤ Fintype.card P) (ε : ℝ≥0∞)

omit [DecidableEq P] in
lemma count (P : Type) [Fintype P] :
    size P = ((Fintype.card P / 8 * 2^(Fintype.card P-3) : ℕ) : ℝ≥0∞) := by
  unfold size Ticket Slot radius
  rw [Fintype.card_prod (Fin (Fintype.card P / 8)) (Fin (2 ^ (Fintype.card P - 3))),
    Fintype.card_fin,Fintype.card_fin]

include h in
omit [DecidableEq P] in
lemma total_mass : (∑ _ : Ticket P, unit P ε) = total P ε := by
  rw [sum_const,card_univ,nsmul_eq_mul]
  change size P * min (size P)⁻¹ ε = _
  have pos : 0 < Fintype.card P / 8 * 2^(Fintype.card P-3) :=
    Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  have ne : size P ≠ 0 := by rw [count]; exact_mod_cast pos.ne'
  rw [mul_min,ENNReal.mul_inv_cancel ne (ENNReal.natCast_ne_top _)]
  rfl

include h in
omit [DecidableEq P] in
lemma normalized : (∑ b : Branch P, mass ε b) = 1 := by
  rw [Fintype.sum_option]
  simp only [mass,total_mass h ε,tsub_add_cancel_of_le (show total P ε ≤ 1 from min_le_left _ _)]

include h in
lemma sum_weights : (∑ a : Draw P, weight ε a) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [weight,←Finset.mul_sum,uniform_total,mul_one,normalized h ε]

def choose (v : Plan P) (b : Branch P) (π : Order P) : Selector P :=
  match b with
  | none => last π
  | some t => if active v t then shift h π t.1 else last π

def pay (v : Plan P) (a : Draw P) := award v (choose h v a.1 a.2)

def perturbed : Rule P where
  law v := mix (weight ε) (pay h v)
  prob v := ⟨by simpa [mix_apply] using sum_weights h ε⟩

def component (v : Plan P) (b : Branch P) (E : Set (Pay P)) :=
  ∑ π : Order P, if award v (choose h v b π) ∈ E then uniform P else 0

lemma formula (v : Plan P) (E : Set (Pay P)) :
    (perturbed h ε).law v E = ∑ b : Branch P, mass ε b * component h v b E := by
  simp only [perturbed,mix_apply,Fintype.sum_prod_type,component,Finset.mul_sum,
    pay,weight,mul_ite,mul_zero]
  rfl

lemma unchanged (v : Plan P)
    (a : ∀ b : Branch P, ∃ e : Equiv.Perm (Order P),
       ∀ π, award v (choose h v b π) = award v (last (e π))) (E : Set (Pay P)) :
    (perturbed h ε).law v E = (randomOrder P).law v E := by
  have g (b : Branch P) : component h v b E = (randomOrder P).law v E := by
    obtain ⟨e,he⟩ := a b
    simp only [component,randomOrder,mix_apply,marginal_eq]
    exact Fintype.sum_equiv e _ _ (fun π => by rw [he])
  simp only [formula,g,←sum_mul,normalized h ε,one_mul]

theorem other_tests :
    StartsZero (perturbed h ε) ∧ Voting (perturbed h ε) ∧ Symmetric (perturbed h ε) := by
  obtain ⟨z,_,q,s⟩ := (characterization (randomOrder P)).mpr rfl
  refine ⟨?_,?_,?_⟩
  · unfold StartsZero at *
    rw [←z]
    ext E _
    exact unchanged h ε 0 (fun _ => ⟨Equiv.refl _,fun π => by simp⟩) E
  · intro k
    apply ae_iff.mpr
    have g (b : Branch P) (π : Order P) :
        award (quota k) (choose h (quota k) b π) = award (quota k) (last π) := by
      cases b with
      | none => rfl
      | some t =>
        simp only [choose]
        split
        · exact harmless h (by assumption) π
        · rfl
    rw [unchanged h ε _ (fun b => ⟨Equiv.refl _,g b⟩)]
    exact ae_iff.mp (q k)
  · intro e E
    have a (b : Branch P) : ∃ e : Equiv.Perm (Order P),
        ∀ π, award pairs (choose h pairs b π) = award pairs (last (e π)) := by
      cases b with
      | none => exact ⟨Equiv.refl _,fun _ => rfl⟩
      | some t =>
        by_cases y : active pairs t
        · exact ⟨flipRanks h,fun π => by simpa [choose,y] using exchange h π t.1⟩
        · exact ⟨Equiv.refl _,fun _ => by simp [choose,y]⟩
    rw [unchanged h ε _ a,unchanged h ε _ a,s]

omit [DecidableEq P] in
lemma exception {X : Type} [Fintype X] (p : X → ℝ≥0∞) (a b : X → Pay P)
    (R : Pay P → Pay P → Prop) (B : X → Prop)
    (ok : ∀ x, ¬ B x → R (a x) (b x))
    (err : (∑ x, if B x then p x else 0) ≤ ε) :
    Stability.ApproxMatch (mix p a) (mix p b) R ε := by
  let mX : MeasurableSpace X := ⊤
  have ma : Measurable a := fun _ _ => trivial
  have mb : Measurable b := fun _ _ => trivial
  let μ : Measure X := ∑ x, p x • Measure.dirac x
  have inst : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  have value (E : Set X) : μ E = ∑ x, if x ∈ E then p x else 0 := by
    simp only [μ,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ E <;> simp [Set.indicator,hx]
  have e (f : X → Pay P) (hf : Measurable f) : μ.map f = mix p f := by
    ext E hE
    rw [Measure.map_apply hf hE,mix_apply,value]
    rfl
  refine ⟨X,mX,μ,a,b,ma,mb,e a ma,e b mb,?_⟩
  apply le_trans (measure_mono (t:={x | B x}) ?_)
  · rw [value]
    exact err
  · intro x hx
    exact Classical.byContradiction fun no => hx (ok x no)

lemma changed {v w : Plan P} (step : dist v w ≤ 1) :
    ∃ B : Branch P → Prop, (∀ b, ¬B b → ∀ π, choose h v b π = choose h w b π) ∧
      (∑ a : Draw P, if B a.1 then weight ε a else 0) ≤ ε := by
  by_cases ex : ∃ t : Ticket P, ¬(active v t ↔ active w t)
  · obtain ⟨t,ht⟩ := ex
    refine ⟨fun b => b = some t,?_,?_⟩
    · intro b no π
      cases b with
      | none => rfl
      | some x =>
        have eq : active v x ↔ active w x := by
          by_contra ne
          exact no (congrArg some (one_change h step ne ht))
        simp only [choose,eq]
    · rw [Fintype.sum_prod_type]
      rw [sum_eq_single_of_mem (some t) (mem_univ _)]
      · have a : (∑ π : Order P, weight ε (some t,π)) = unit P ε := by
          simp only [weight,mass,← mul_sum,uniform_total,mul_one]
        refine le_trans ?_ (show unit P ε ≤ ε from min_le_right _ _)
        rw [←a]
        apply sum_le_sum
        intro π _
        split <;> simp
      · intro b _ ne
        apply sum_eq_zero
        intro π _
        exact ite_eq_right ne
  · push Not at ex
    refine ⟨fun _ => False,?_,by simp⟩
    intro b _ π
    cases b with
    | none => rfl
    | some t => simp only [choose,ex t]

lemma matched {v : Plan P} (T : Team P) (d : ℝ) (a : Draw P)
    (eq : choose h v a.1 a.2 = choose h (v + Pi.single T d) a.1 a.2) :
    ∃ i : ↥T.val, pay h (v + Pi.single T d) a = pay h v a + Pi.single i.val d := by
  refine ⟨choose h v a.1 a.2 T,?_⟩
  unfold pay
  rw [←eq,award_add,award_single]

lemma law_mix (v : Plan P) :
    (perturbed h ε).law v = mix (weight ε) (pay h v) := rfl

lemma on_step {v w : Plan P} (T : Team P) (d : ℝ)
    (e : w = v + Pi.single T d) (step : dist v w ≤ 1) :
    Stability.ApproxMatch ((perturbed h ε).law v) ((perturbed h ε).law w)
      (fun x y => ∃ i : ↥T.val, y = x + Pi.single i.val d) ε := by
  rw [law_mix,law_mix]
  obtain ⟨B,ok,err⟩ := changed h ε (v:=v) (w:=w) step
  refine exception (X:=Draw P) (P:=P) ε (weight ε) (pay h v) (pay h w)
    (fun x y => ∃ i : ↥T.val, y = x + Pi.single i.val d) (fun a => B a.1) ?_ err
  intro a no
  have hx := ok a.1 no a.2
  rw [e] at hx ⊢
  exact matched h (v:=v) T d a hx

lemma near (v : Plan P) (T : Team P) (d : ℝ) :
    ∃ w, w = v + Pi.single T d ∧ dist v w ≤ 1 :=
  ⟨_,rfl,unit_step v T d⟩

theorem imperfect : Stability.LocalError (perturbed h ε) ε := by
  intro v T d _
  obtain ⟨w,eq,step⟩ := near v T d
  have q := on_step h ε T d eq step
  rw [eq] at q
  exact q

lemma ordinary (v : Plan P) (E : Set (Pay P)) :
    component h v none E = (randomOrder P).law v E := by
  simp only [component,choose,randomOrder,mix_apply,marginal_eq]
  rfl

lemma upper (v : Plan P) (E : Set (Pay P)) :
    (perturbed h ε).law v E ≤ (randomOrder P).law v E + total P ε := by
  rw [formula,Fintype.sum_option,ordinary]
  apply add_le_add
  · exact mul_le_of_le_one_left' (show mass (P:=P) ε none ≤ 1 from tsub_le_self)
  · rw [←total_mass h ε]
    apply sum_le_sum
    intro t _
    have c : component h v (some t) E ≤ 1 := by
      apply le_trans _ (uniform_total P).le
      apply sum_le_sum
      intro π _
      split <;> simp
    exact mul_le_of_le_one_right' c

lemma lower (v : Plan P) (E : Set (Pay P)) (hE : MeasurableSet E) :
    (randomOrder P).law v E ≤ (perturbed h ε).law v E + total P ε := by
  have e := upper h ε v Eᶜ
  have z := prob_compl_eq_one_sub (μ:=(randomOrder P).law v) hE.compl
  rw [compl_compl] at z
  rw [z,tsub_le_iff_right]
  calc
    1 = (perturbed h ε).law v E + (perturbed h ε).law v Eᶜ := by
      rw [measure_add_measure_compl hE,measure_univ]
    _ ≤ (perturbed h ε).law v E + ((randomOrder P).law v Eᶜ + total P ε) := add_le_add le_rfl e
    _ = _ := by ac_rfl

/-- An event witnessing the exact total variation distance. -/
theorem witness :
    ∃ (z : Plan P) (E : Set (Pay P)), MeasurableSet E ∧
      (randomOrder P).law z E = 0 ∧ (perturbed h ε).law z E = total P ε := by
  obtain ⟨z,inj,act⟩ := all_active h
  let E := (Set.range (marginal z))ᶜ
  have zero : (randomOrder P).law z E = 0 := by
    simp only [randomOrder,mix_apply]
    apply sum_eq_zero
    intro π _
    exact ite_eq_right (fun n => n ⟨π,rfl⟩)
  have full (t : Ticket P) : component h z (some t) E = 1 := by
    apply Eq.trans _ (uniform_total P)
    apply sum_congr rfl
    intro π _
    rw [choose,ite_eq_left (act t)]
    apply ite_eq_left
    rintro ⟨τ,e⟩
    rw [marginal_eq] at e
    exact bad h π t.1 ((good_iff _).mpr ⟨τ,inj e⟩)
  refine ⟨z,E,(Set.finite_range (marginal z)).measurableSet.compl,zero,?_⟩
  rw [formula,Fintype.sum_option,ordinary,zero,mul_zero,zero_add]
  simp only [full,mul_one,mass,total_mass h ε]

include h in
/-- The voting, zero and symmetry tests hold exactly. A game and an
event attain min(1, floor(n/8) 2^(n-3) ε), which is also an upper bound
on every event discrepancy of this rule. -/
theorem sharpness :
    ∃ F : Rule P, StartsZero F ∧ Voting F ∧ Symmetric F ∧ Stability.LocalError F ε ∧
      (∀ v E, MeasurableSet E →
        F.law v E ≤ (randomOrder P).law v E + total P ε ∧
        (randomOrder P).law v E ≤ F.law v E + total P ε) ∧
      ∃ (z : Plan P) (E : Set (Pay P)), MeasurableSet E ∧
        (randomOrder P).law z E = 0 ∧ F.law z E = total P ε := by
  obtain ⟨a,b,c⟩ := other_tests h ε
  exact ⟨perturbed h ε,a,b,c,imperfect h ε,
    fun v E m => ⟨upper h ε v E,lower h ε v E m⟩,witness h ε⟩

#print axioms sharpness
#print axioms count
end Bonus.Sharpness
