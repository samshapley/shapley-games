module
public import Shapley.Uncertainty.Sharp

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Risk.Law

/-! # Several games under the same predecessor law -/

variable {Ω J : Type} [Fintype Ω] [Fintype J] (L : Law Ω)

lemma E_sum (f : J → Ω → ℝ) :
    L.E (fun x => ∑ i, f i x) = ∑ i, L.E (f i) := by
  simp only [E,mul_sum]
  rw [sum_comm]

lemma E_zero {f : Ω → ℝ} (hn : ∀ x, 0 ≤ f x) (hz : L.E f = 0)
    {x : Ω} (hp : 0 < L.p x) : f x = 0 := by
  have h := (sum_eq_zero_iff_of_nonneg
    (fun y _ => mul_nonneg (L.nonneg y) (hn y))).mp hz x (mem_univ _)
  exact (mul_eq_zero.mp h).resolve_left hp.ne'

lemma E_eq {f g : Ω → ℝ} (eq : ∀ x, 0 < L.p x → f x = g x) :
    L.E f = L.E g := by
  apply sum_congr rfl
  intro x _
  rcases (L.nonneg x).eq_or_lt with e|e
  · simp [←e]
  · rw [eq x e]

def openEvent (x : Ω) : ℝ := if x = L.z then 0 else 1

lemma open_mass : L.E L.openEvent = 1-L.p L.z := by
  have e : L.openEvent = fun x => 1 - if x = L.z then 1 else 0 := by
    funext x; unfold openEvent; split <;> simp
  rw [e,Esub,Econst]
  simp [E]

lemma mean_error {H : Ω → ℝ} (hz : H L.z = 0) :
    L.E (fun w => ((1-L.p L.z)*H w - L.E H * L.openEvent w)^2) =
    (1-L.p L.z) * ((1-L.p L.z)*L.E (fun w => H w^2) - (L.E H)^2) := by
  let q := 1-L.p L.z
  have e (w) : (q*H w - L.E H * L.openEvent w)^2 =
      q^2 * (H w)^2 - (2*q*L.E H)*H w + (L.E H)^2 * L.openEvent w := by
    by_cases eq : w = L.z
    · simp [openEvent,eq,hz]
    · simp [openEvent,eq]; ring
  change L.E (fun w => (q*H w - L.E H * L.openEvent w)^2) = q * (q * _ - _)
  simp only [e,Eadd,Esub,Escale,open_mass,q]
  ring

lemma cross_nonneg (a : J → ℝ) (h : ∀ i, 0 ≤ a i) :
    0 ≤ (∑ i, a i)^2 - ∑ i, (a i)^2 := by
  rw [sub_nonneg,pow_two,Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => h j) hi) (h i)

lemma scatter (a : J → ℝ) :
    (∑ i, ((Fintype.card J:ℝ)*a i - ∑ j, a j)^2) =
    (Fintype.card J:ℝ) * ((Fintype.card J:ℝ)*(∑ i, (a i)^2) - (∑ i, a i)^2) := by
  let k := (Fintype.card J : ℝ)
  let t := ∑ i, a i
  have e (i) : (k*a i - t)^2 = k^2*(a i)^2 - (2*k*t)*a i + t^2 := by ring
  change (∑ i, (k*a i - t)^2) = k * (k*(∑ i,(a i)^2) - t^2)
  simp only [e,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,t,k]
  ring

variable (f : J → Ω → ℝ)
def joined (w : Ω) := ∑ i, f i w

def gap₁ := (1-L.p L.z)*L.E (fun w => (joined f w)^2) - (L.E (joined f))^2
def gap₂ := L.E (fun w => (joined f w)^2 - ∑ i, (f i w)^2)
def gap₃ := (Fintype.card J:ℝ) * (∑ i, (L.E (f i))^2) - (L.E (joined f))^2
def gap := ((Fintype.card J:ℝ)-1+L.p L.z)*L.V (joined f) -
    (Fintype.card J:ℝ)*L.p L.z*(∑ i,L.V (f i))

lemma decompose : L.gap f =
    ((Fintype.card J:ℝ)-1)*L.gap₁ f + (Fintype.card J:ℝ)*L.p L.z*L.gap₂ f +
    L.p L.z * L.gap₃ f := by
  have e : L.E (fun w => ∑ i, (f i w)^2) =
      ∑ i, L.E (fun w => (f i w)^2) := L.E_sum (fun i w => (f i w)^2)
  simp only [gap,gap₁,gap₂,gap₃,V,sum_sub_distrib,Esub,e]
  ring

lemma gaps (hk : 2 ≤ Fintype.card J) (hv : ∀ i, L.Valid (f i)) :
    0 ≤ L.gap₁ f ∧ 0 ≤ L.gap₂ f ∧ 0 ≤ L.gap₃ f := by
  have hp : 0 < 1 - L.p L.z := sub_pos.mpr L.lt
  have k : 0 < (Fintype.card J:ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card J)
  have h : joined f L.z = 0 := sum_eq_zero fun i _ => (hv i).2
  refine ⟨?_,L.Enonneg (fun w => cross_nonneg _ fun i => (hv i).1 w),?_⟩
  · apply nonneg_of_mul_nonneg_right _ hp
    unfold gap₁
    rw [←L.mean_error h]
    exact L.Enonneg fun _ => sq_nonneg _
  · apply nonneg_of_mul_nonneg_right _ k
    unfold gap₃ joined
    rw [E_sum,←scatter (fun i => L.E (f i))]
    exact sum_nonneg fun _ _ => sq_nonneg _

/-- The variance guarantee for any number of nonnegative excess profiles. -/
theorem many (hk : 2 ≤ Fintype.card J) (hv : ∀ i, L.Valid (f i)) :
    ((Fintype.card J:ℝ)*L.p L.z/((Fintype.card J:ℝ)-1+L.p L.z)) *
       ∑ i,L.V (f i) ≤ L.V (joined f) := by
  have k : (1:ℝ) < Fintype.card J := by exact_mod_cast hk
  have p := L.pos
  have h := L.gaps f hk hv
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith),mul_comm (L.V _),←sub_nonneg]
  change 0 ≤ L.gap f
  rw [decompose]
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr k.le) h.1)
    (mul_nonneg (by positivity) h.2.1)) (mul_nonneg p.le h.2.2)


lemma gap_zero (hk : 2 ≤ Fintype.card J) (hv : ∀ i, L.Valid (f i)) (he : L.gap f = 0) :
    L.gap₁ f = 0 ∧ L.gap₂ f = 0 ∧ L.gap₃ f = 0 := by
  have k : (1:ℝ) < Fintype.card J := by exact_mod_cast hk
  have p := L.pos
  have h := L.gaps f hk hv
  have a := mul_nonneg (sub_nonneg.mpr k.le) h.1
  have b := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ Fintype.card J) p.le) h.2.1
  have c := mul_nonneg p.le h.2.2
  rw [decompose] at he
  refine ⟨?_,?_,?_⟩
  · exact (mul_eq_zero.mp (show ((Fintype.card J:ℝ)-1)*L.gap₁ f = 0 by linarith)).resolve_left
      (sub_pos.mpr k).ne'
  · exact (mul_eq_zero.mp (show (Fintype.card J:ℝ)*L.p L.z*L.gap₂ f = 0 by linarith)).resolve_left
      (by positivity)
  · exact (mul_eq_zero.mp (show L.p L.z*L.gap₃ f = 0 by linarith)).resolve_left p.ne'

lemma no_overlap {a : J → ℝ} (h : ∀ i, 0 ≤ a i)
    (hz : (∑ i, a i)^2 - ∑ i, (a i)^2 = 0) (j : J) (hj : a j ≠ 0) :
    ∑ i, a i = a j ∧ ∀ i, i ≠ j → a i = 0 := by
  have e : (∑ i, a i * ∑ k, a k) = ∑ i, (a i)^2 := by
    rw [←sum_mul,←pow_two]
    exact sub_eq_zero.mp hz
  have le (i) (hi : i ∈ univ) : (a i)^2 ≤ a i * ∑ k, a k := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun x _ => h x) hi) (h i)
  have equal := (sum_eq_sum_iff_of_le le).mp e.symm j (mem_univ _)
  rw [pow_two] at equal
  have tot := (mul_left_cancel₀ hj equal).symm
  have rem : ∑ i ∈ univ.erase j, a i = 0 := by
    have t := sum_erase_add univ a (mem_univ j)
    rw [tot] at t
    exact add_right_cancel (t.trans (zero_add _).symm)
  exact ⟨tot,fun i ne => (sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp rem i
    (mem_erase.mpr ⟨ne,mem_univ _⟩)⟩

def part (c : Ω → J) (i : J) (x : Ω) : ℝ :=
  if x = L.z then 0 else if c x = i then 1 else 0

def EqualSplit (J : Type) [Fintype J] : Prop :=
  ∃ c : Ω → J, ∀ i, (Fintype.card J:ℝ) * L.E (L.part c i) = 1-L.p L.z

lemma equal_iff (hk : 2 ≤ Fintype.card J) :
    L.EqualSplit J ↔ ∃ f : J → Ω → ℝ, (∀ i, L.Valid (f i)) ∧
      0 < L.E (joined f) ∧ L.gap f = 0 := by
  let k := (Fintype.card J:ℝ)
  let q := 1-L.p L.z
  have hp : 0 < q := sub_pos.mpr L.lt
  have kp : 0 < k := by unfold k; exact_mod_cast (by omega : 0 < Fintype.card J)
  constructor
  · rintro ⟨c,hc⟩
    have tot : joined (L.part c) = L.openEvent := by
      funext w
      by_cases e : w = L.z <;> simp [joined,part,openEvent,e]
    have he : L.E (joined (L.part c)) = q := by rw [tot,L.open_mass]
    refine ⟨L.part c,?_,by rw [he]; exact hp,?_⟩
    · intro i
      constructor
      · intro w; unfold part; split_ifs <;> simp
      · simp [part]
    · have s : (fun w => (joined (L.part c) w)^2) = joined (L.part c) := by
        funext w
        rw [tot]
        unfold openEvent; split <;> simp
      have a : L.gap₁ (L.part c) = 0 := by
        unfold gap₁
        rw [s,he]
        unfold q
        ring
      have b : L.gap₂ (L.part c) = 0 := by
        have e (w i) : (L.part c i w)^2 = L.part c i w := by unfold part; split_ifs <;> simp
        unfold gap₂
        have m : (fun w => (joined (L.part c) w)^2 - ∑ i, (L.part c i w)^2) =
            fun _ => (0:ℝ) := by
          funext w
          rw [show (joined (L.part c) w)^2 = _ from congrFun s w]
          simp only [e,joined,sub_self]
        rw [m,L.Econst]
      have d : L.gap₃ (L.part c) = 0 := by
        apply (mul_eq_zero.mp (show k * L.gap₃ (L.part c) = 0 from ?_)).resolve_left kp.ne'
        have sc := scatter (fun i => L.E (L.part c i))
        have te : ∑ i, L.E (L.part c i) = q := by rw [←L.E_sum]; exact he
        rw [te] at sc
        have zero (i) : (Fintype.card J:ℝ)*L.E (L.part c i)-q = 0 := sub_eq_zero.mpr (hc i)
        simp only [zero,zero_pow (by decide : 2 ≠ 0),sum_const_zero] at sc
        unfold gap₃
        rw [he]
        exact sc.symm
      rw [decompose,a,b,d]
      ring
  · rintro ⟨f,hv,hpos,hg⟩
    have H0 : joined f L.z = 0 := sum_eq_zero fun i _ => (hv i).2
    obtain ⟨a,b,d⟩ := gap_zero L f hk hv hg
    have he (w) (hw : 0 < L.p w) : q * joined f w = L.E (joined f) * L.openEvent w := by
      have hzero : L.E (fun w => (q*joined f w - L.E (joined f)*L.openEvent w)^2) = 0 := by
        unfold q
        rw [L.mean_error H0]
        exact mul_eq_zero_of_right _ a
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (L.E_zero (fun _ => sq_nonneg _) hzero hw))
    have sc := scatter (fun i => L.E (f i))
    have jd : ∑ i, L.E (f i) = L.E (joined f) := (L.E_sum f).symm
    rw [jd] at sc
    have hsum : ∑ i, (k*L.E (f i) - L.E (joined f))^2 = 0 :=
      sc.trans (mul_eq_zero_of_right _ d)
    have means (i) : k*L.E (f i) = L.E (joined f) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
        hsum i (mem_univ _)))
    obtain ⟨j₀⟩ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    have pick (w : Ω) : ∃ j : J, 0 < L.p w → w ≠ L.z → f j w ≠ 0 := by
      by_cases g : 0 < L.p w ∧ w ≠ L.z
      · by_contra! bad
        have e := he w g.1
        have z : joined f w = 0 := sum_eq_zero fun i _ => (bad i).2.2
        rw [z,show L.openEvent w = 1 by simp [openEvent,g.2],mul_one,mul_zero] at e
        exact hpos.ne e
      · exact ⟨j₀,fun h n => (g ⟨h,n⟩).elim⟩
    choose c hc using pick
    refine ⟨c,?_⟩
    intro i
    have e : q*L.E (f i) = L.E (joined f)*L.E (L.part c i) := by
      rw [←Escale,←Escale]
      apply L.E_eq
      intro w hw
      by_cases z : w = L.z
      · simp [part,z,(hv i).2]
      have hn (j) := (hv j).1 w
      have cross : (joined f w)^2 - ∑ j, (f j w)^2 = 0 :=
        L.E_zero (fun x => cross_nonneg (fun j => f j x) fun j => (hv j).1 x) b hw
      have sep := no_overlap (a:=fun j => f j w) hn cross (c w) (hc w hw z)
      by_cases fit : c w = i
      · subst i
        have a' := he w hw
        have e' : joined f w = f (c w) w := sep.1
        rw [e'] at a'
        simpa [part,openEvent,z] using a'
      · simp [part,z,fit,sep.2 i (Ne.symm fit)]
    apply mul_left_cancel₀ hpos.ne'
    change L.E (joined f) * (k*L.E (L.part c i)) = L.E (joined f)*q
    rw [mul_left_comm,←e,mul_left_comm,means,mul_comm]


lemma positive_variance {g : Ω → ℝ} (hv : L.Valid g) (he : 0 < L.E g) :
    0 < L.V g := by
  have e := L.mean_error hv.2
  have n : 0 ≤ (1-L.p L.z)*L.E (fun w => g w ^ 2) - (L.E g)^2 := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr L.lt)
    rw [←e]
    exact L.Enonneg fun _ => sq_nonneg _
  have t : 0 < L.E (fun w => g w^2) := by
    by_contra! bad
    linarith only [n,mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr L.lt).le bad,sq_pos_of_pos he]
  unfold V
  linarith only [n,mul_pos L.pos t]

theorem equality (hk : 2 ≤ Fintype.card J) :
    L.EqualSplit J ↔ ∃ f : J → Ω → ℝ, (∀ i, L.Valid (f i)) ∧ 0 < L.V (joined f) ∧
      ((Fintype.card J:ℝ)*L.p L.z/((Fintype.card J:ℝ)-1+L.p L.z)) *
        ∑ i,L.V (f i) = L.V (joined f) := by
  have k : (1:ℝ) < Fintype.card J := by exact_mod_cast hk
  have p := L.pos
  rw [L.equal_iff hk]
  constructor
  · rintro ⟨F,hf,pos,e⟩
    have hn : L.Valid (joined F) := ⟨fun w => sum_nonneg fun i _ => (hf i).1 w,
      sum_eq_zero fun i _ => (hf i).2⟩
    refine ⟨F,hf,L.positive_variance hn pos,?_⟩
    rw [div_mul_eq_mul_div,div_eq_iff (by linarith),mul_comm (L.V _)]
    exact (sub_eq_zero.mp e).symm
  · rintro ⟨F,hf,pos,e⟩
    refine ⟨F,hf,?_,?_⟩
    · have hn (w) : 0 ≤ joined F w := sum_nonneg fun i _ => (hf i).1 w
      apply (L.Enonneg hn).lt_of_ne
      intro eq
      have ex : L.E (fun w => (joined F w)^2) = L.E (fun _ => 0) :=
        L.E_eq fun _ h => by rw [L.E_zero hn eq.symm h,zero_pow (by decide : 2 ≠ 0)]
      unfold V at pos
      rw [ex,L.Econst,←eq] at pos
      norm_num at pos
    · rw [div_mul_eq_mul_div,div_eq_iff (by linarith),mul_comm (L.V _)] at e
      exact sub_eq_zero.mpr e.symm

#print axioms many
#print axioms equality
end Risk.Law
