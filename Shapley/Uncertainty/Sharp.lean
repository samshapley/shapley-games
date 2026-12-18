module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Risk

/-! # Optimal lower bound under any finite predecessor law

The special outcome z is the empty predecessor set. Both nonnegative
excess contributions must vanish there. Other outcomes may have zero mass.
-/

variable {Ω : Type} [Fintype Ω]

structure Law (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  z : Ω
  nonneg : ∀ w, 0 ≤ p w
  total : ∑ w, p w = 1
  pos : 0 < p z
  lt : p z < 1

namespace Law
variable (L : Law Ω)

def E (f : Ω → ℝ) := ∑ w, L.p w * f w
def V (f : Ω → ℝ) := L.E (fun w => f w ^ 2) - (L.E f)^2
def Valid (f : Ω → ℝ) : Prop := (∀ w, 0 ≤ f w) ∧ f L.z = 0

lemma Eadd (f g : Ω → ℝ) : L.E (fun w => f w + g w) = L.E f + L.E g := by
  simp only [E,mul_add,sum_add_distrib]
lemma Esub (f g : Ω → ℝ) : L.E (fun w => f w - g w) = L.E f - L.E g := by
  simp only [E,mul_sub,sum_sub_distrib]
lemma Escale (a : ℝ) (f : Ω → ℝ) : L.E (fun w => a * f w) = a * L.E f := by
  unfold E
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..
lemma Econst (a : ℝ) : L.E (fun _ => a) = a := by
  simp only [E,←sum_mul,L.total,one_mul]
lemma Enonneg {f : Ω → ℝ} (h : ∀ w, 0 ≤ f w) : 0 ≤ L.E f :=
  sum_nonneg fun w _ => mul_nonneg (L.nonneg w) (h w)

lemma Vnonneg (f : Ω → ℝ) : 0 ≤ L.V f := by
  have h : 0 ≤ L.E (fun w => f w ^ 2 - (2*L.E f) * f w + (L.E f)^2) := by
    apply L.Enonneg
    intro w
    linarith only [sq_nonneg (f w - L.E f)]
  rw [Eadd,Esub,Escale,Econst] at h
  unfold V
  linarith

lemma Vscale (a : ℝ) (f : Ω → ℝ) : L.V (fun w => a * f w) = a^2 * L.V f := by
  simp only [V,mul_pow,Escale]
  ring

/-- Indicator of one family of nonempty predecessor sets. -/
def I (s : Ω → Bool) (w : Ω) : ℝ := if w = L.z then 0 else if s w then 1 else 0
def a (s : Ω → Bool) := L.E (L.I s)
def b (s : Ω → Bool) := L.a (fun w => !(s w))
def Balanced (s : Ω → Bool) := ∀ t, (L.a s - L.b s)^2 ≤ (L.a t - L.b t)^2
def rho (s : Ω → Bool) := Real.sqrt ((L.a s * L.b s) / ((1-L.a s)*(1-L.b s)))

lemma exists_balanced : ∃ s, L.Balanced s := by
  obtain ⟨s,_,h⟩ := exists_min_image (univ : Finset (Ω → Bool))
    (fun t => (L.a t - L.b t)^2) univ_nonempty
  exact ⟨s,fun t => h t (mem_univ t)⟩

lemma masses (s : Ω → Bool) : L.a s + L.b s = 1 - L.p L.z := by
  have e (w : Ω) : L.I s w + L.I (fun v => !(s v)) w = 1 - if w = L.z then 1 else 0 := by
    by_cases h : w = L.z <;> cases hs : s w <;> simp [I,h,hs]
  unfold b a
  rw [←L.Eadd]
  simp only [e,Esub,Econst]
  simp [E]

lemma a0 (s : Ω → Bool) : 0 ≤ L.a s := by
  apply L.Enonneg
  intro w
  unfold I
  split_ifs <;> simp
lemma b0 (s : Ω → Bool) : 0 ≤ L.b s := L.a0 _
lemma a1 (s : Ω → Bool) : 0 < 1 - L.a s := by linarith [L.b0 s,L.masses s,L.pos]
lemma b1 (s : Ω → Bool) : 0 < 1 - L.b s := by linarith [L.a0 s,L.masses s,L.pos]
lemma rho0 (s : Ω → Bool) : 0 ≤ L.rho s := Real.sqrt_nonneg _
lemma rho_sq (s : Ω → Bool) :
    L.rho s ^ 2 = (L.a s * L.b s) / ((1-L.a s)*(1-L.b s)) :=
  Real.sq_sqrt (div_nonneg (mul_nonneg (L.a0 s) (L.b0 s))
    (mul_pos (L.a1 s) (L.b1 s)).le)

lemma denom (s : Ω → Bool) : (1-L.a s)*(1-L.b s) = L.p L.z + L.a s * L.b s := by
  linarith [L.masses s]

lemma rho1 (s : Ω → Bool) : 0 < 1-L.rho s := by
  have h : L.rho s ^ 2 < 1 := by
    rw [L.rho_sq,div_lt_iff₀ (mul_pos (L.a1 s) (L.b1 s)),L.denom]
    linarith [L.pos]
  nlinarith [sq_nonneg (1-L.rho s)]

lemma rho_max {s : Ω → Bool} (hs : L.Balanced s) (t : Ω → Bool) :
    L.a t * L.b t ≤ L.rho s ^ 2 * ((1-L.a t)*(1-L.b t)) := by
  have e := congrArg (fun x : ℝ => x^2) ((L.masses s).trans (L.masses t).symm)
  have le : L.a t * L.b t ≤ L.a s * L.b s := by linarith [hs t]
  rw [L.rho_sq,div_mul_eq_mul_div,le_div_iff₀ (mul_pos (L.a1 s) (L.b1 s)),L.denom,L.denom]
  linarith only [mul_le_mul_of_nonneg_left le L.pos.le]

lemma indicator_V (s : Ω → Bool) : L.V (L.I s) = L.a s * (1-L.a s) := by
  have e (w : Ω) : L.I s w ^ 2 = L.I s w := by unfold I; split_ifs <;> simp
  simp only [V,e,a]
  ring


lemma Vadd (f g : Ω → ℝ) :
    L.V (fun w => f w + g w) = L.V f + L.V g +
      2*(L.E (fun w => f w * g w) - L.E f * L.E g) := by
  have e (w : Ω) : (f w + g w)^2 = f w^2 + g w^2 + 2*(f w*g w) := by ring
  simp only [V,e,Eadd,Escale]
  ring

lemma Vsub (f g : Ω → ℝ) :
    L.V (fun w => f w - g w) = L.V f + L.V g -
      2*(L.E (fun w => f w * g w) - L.E f * L.E g) := by
  have e (w : Ω) : (f w - g w)^2 = f w^2 + g w^2 - 2*(f w*g w) := by ring
  simp only [V,e,Eadd,Esub,Escale]
  ring

lemma Vshift (f : Ω → ℝ) (c : ℝ) : L.V (fun w => f w - c) = L.V f := by
  rw [L.Vsub f (fun _ => c)]
  have e : L.E (fun w => f w * c) = c * L.E f := by
    simp only [mul_comm _ c,Escale]
  rw [e,Econst]
  simp only [V,Econst]
  ring

/-- A support-sensitive Cauchy--Schwarz inequality. -/
lemma supported (f : Ω → ℝ) (t : Ω → Bool)
    (hf : ∀ w, L.I t w = 0 → f w = 0) :
    (1-L.a t)*(L.E f)^2 ≤ L.a t * L.V f := by
  have cs : (L.E f)^2 ≤ L.a t * L.E (fun w => (f w)^2) := by
    unfold a E
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro w _
      apply mul_nonneg (L.nonneg w)
      unfold I
      split_ifs <;> simp
    · exact fun w _ => mul_nonneg (L.nonneg w) (sq_nonneg _)
    · intro w _
      by_cases e : L.I t w = 0
      · simp [hf w e,e]
      · have h : L.I t w = 1 := by unfold I at *; split_ifs at * <;> simp_all
        rw [h]
        apply le_of_eq
        ring
  unfold V
  linarith

/-- With separated supports the optimal split controls the covariance. -/
lemma separate_bound {s : Ω → Bool} (hs : L.Balanced s) (t : Ω → Bool)
    (f g : Ω → ℝ) (hf : ∀ w, L.I t w = 0 → f w = 0)
    (hg : ∀ w, L.I (fun u => !(t u)) w = 0 → g w = 0) :
    (1-L.rho s) * (L.V f + L.V g) ≤ L.V (fun w => f w + g w) := by
  have xf := L.supported f t hf
  have xg : (1-L.b t)*(L.E g)^2 ≤ L.b t * L.V g := L.supported g _ hg
  have cs : (L.E f * L.E g)^2 ≤ L.rho s ^ 2 * (L.V f * L.V g) := by
    have m := mul_le_mul xf xg (mul_nonneg (L.b1 t).le (sq_nonneg _))
      (mul_nonneg (L.a0 t) (L.Vnonneg f))
    have n := mul_le_mul_of_nonneg_right (L.rho_max hs t)
      (mul_nonneg (L.Vnonneg f) (L.Vnonneg g))
    apply le_of_mul_le_mul_left _ (mul_pos (L.a1 t) (L.b1 t))
    linarith only [m,n]
  have bound : 2 * (L.E f * L.E g) ≤ L.rho s * (L.V f + L.V g) := by
    apply le_of_sq_le_sq _ (mul_nonneg (L.rho0 s) (add_nonneg (L.Vnonneg f) (L.Vnonneg g)))
    linarith only [cs,mul_nonneg (sq_nonneg (L.rho s)) (sq_nonneg (L.V f - L.V g))]
  have fg : (fun w => f w * g w) = (fun _ => (0 : ℝ)) := by
    funext w
    cases e : t w
    · rw [hf w (by simp [I,e]),zero_mul]
    · rw [hg w (by simp [I,e]),mul_zero]
  rw [Vadd,fg,Econst]
  linarith

/-- Move all mass at each outcome to the variable with larger centered
value. This cannot decrease the sum of the two variances. -/
lemma push (f g k : Ω → ℝ)
    (hk : ∀ w, 0 ≤ ((f w - L.E f) - (g w - L.E g)) * k w) :
    L.V f + L.V g ≤ L.V (fun w => f w + k w) + L.V (fun w => g w - k w) := by
  have he := L.Enonneg hk
  simp only [sub_mul,Esub,Escale] at he
  rw [Vadd,Vsub]
  linarith [L.Vnonneg k]

def Bounds (C : ℝ) : Prop :=
  ∀ f g, L.Valid f → L.Valid g →
    C * (L.V f + L.V g) ≤ L.V (fun w => f w + g w)

theorem lower {s : Ω → Bool} (hs : L.Balanced s) : L.Bounds (1-L.rho s) := by
  intro f g hf hg
  let t := fun w => decide (g w - L.E g ≤ f w - L.E f)
  let k := fun w => if t w then g w else -f w
  have hk (w) : 0 ≤ ((f w - L.E f) - (g w - L.E g)) * k w := by
    by_cases h : g w - L.E g ≤ f w - L.E f
    · simpa only [k,t,decide_eq_true_eq,ite_eq_left h] using mul_nonneg (sub_nonneg.mpr h) (hg.1 w)
    · simpa only [k,t,decide_eq_true_eq,ite_eq_right h] using mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (le_of_not_ge h)) (neg_nonpos.mpr (hf.1 w))
  apply (mul_le_mul_of_nonneg_left (L.push f g k hk) (L.rho1 s).le).trans
  have e := L.separate_bound hs t (fun w => f w + k w) (fun w => g w - k w)
    (by
      intro w hw
      by_cases he : w = L.z
      · simp [k, he,hf.2,hg.2]
      · cases ht : t w <;> simp [I,he,ht,k] at hw ⊢)
    (by
      intro w hw
      by_cases he : w = L.z
      · simp [k,he,hf.2,hg.2]
      · cases ht : t w <;> simp [I,he,ht,k] at hw ⊢)
  have id (w) : f w + k w + (g w - k w) = f w + g w := by ring
  simpa only [id] using e


lemma valid_I (s : Ω → Bool) : L.Valid (L.I s) := by
  constructor
  · intro w
    unfold I
    split_ifs <;> simp
  · simp [I]

lemma valid_scale {f : Ω → ℝ} (hf : L.Valid f) (a : ℝ) (ha : 0 ≤ a) :
    L.Valid (fun w => a * f w) :=
  ⟨fun w => mul_nonneg ha (hf.1 w),by simp [hf.2]⟩

lemma bound_le_one {C : ℝ} (h : L.Bounds C) : C ≤ 1 := by
  let s : Ω → Bool := fun _ => true
  have a : 0 < L.a s := by
    have b : L.b s = 0 := by simp [b,s,Law.a,I,E]
    linarith [L.masses s,L.lt]
  have v0 : L.V (fun _ => 0) = 0 := by simp [V,Econst]
  have m := h _ (fun _ => 0) (L.valid_I s) ⟨fun _ => le_rfl,rfl⟩
  simp only [v0,add_zero] at m
  have pos : 0 < L.V (L.I s) := by rw [indicator_V]; exact mul_pos a (L.a1 s)
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using m) pos

lemma exact_product (s : Ω → Bool) :
    (Real.sqrt (L.b s * (1-L.b s)) * L.a s) *
      (Real.sqrt (L.a s * (1-L.a s)) * L.b s) =
    L.rho s * ((L.a s * (1-L.a s)) * (L.b s * (1-L.b s))) := by
  have ha := L.a0 s
  have hb := L.b0 s
  have h1 := L.a1 s
  have h2 := L.b1 s
  have d : L.rho s ^ 2 * ((1-L.a s)*(1-L.b s)) = L.a s * L.b s :=
    (eq_div_iff (mul_pos h1 h2).ne').mp (L.rho_sq s)
  have hr := L.rho0 s
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  simp only [mul_pow,Real.sq_sqrt (mul_nonneg ha h1.le),Real.sq_sqrt (mul_nonneg hb h2.le)]
  linear_combination -(L.a s)^2*(L.b s)^2*(1-L.a s)*(1-L.b s)*d

/-- A pair of scaled indicators attains the asserted coefficient.
No balancing assumption is needed for this direction. -/
theorem saturated (s : Ω → Bool) :
    ∃ f g, L.Valid f ∧ L.Valid g ∧ 0 < L.V f + L.V g ∧
      (1-L.rho s) * (L.V f + L.V g) = L.V (fun w => f w + g w) := by
  by_cases e : L.a s * L.b s = 0
  · let u : Ω → Bool := fun _ => true
    have a : 0 < L.a u := by
      have b : L.b u = 0 := by simp [b,u,Law.a,I,E]
      linarith [L.masses u,L.lt]
    have positive : 0 < L.V (L.I u) := by rw [indicator_V]; exact mul_pos a (L.a1 u)
    have v0 : L.V (fun _ => 0) = 0 := by simp [V,Econst]
    refine ⟨L.I u,fun _ => 0,L.valid_I u,⟨fun _ => le_rfl,rfl⟩,?_,?_⟩
    · simpa only [v0,add_zero] using positive
    simp [rho,e,v0]
  have ap := (L.a0 s).lt_of_ne (Ne.symm (left_ne_zero_of_mul e))
  have bp := (L.b0 s).lt_of_ne (Ne.symm (right_ne_zero_of_mul e))
  let t := fun w => !(s w)
  let A := L.a s * (1-L.a s)
  let B := L.b s * (1-L.b s)
  have ha : 0 < A := mul_pos ap (L.a1 s)
  have hb : 0 < B := mul_pos bp (L.b1 s)
  let f := fun w => Real.sqrt B * L.I s w
  let g := fun w => Real.sqrt A * L.I t w
  have vf : L.V f = A*B := by
    unfold f
    rw [Vscale,Real.sq_sqrt hb.le,indicator_V,mul_comm]
  have vg : L.V g = A*B := by
    unfold g
    rw [Vscale,Real.sq_sqrt ha.le,indicator_V]
    rfl
  have fg : (fun w => f w * g w) = (fun _ => 0) := by
    funext w
    cases e : s w <;> simp [f,g,t,I,e]
  have pr : L.E f * L.E g = L.rho s * (A*B) := by
    unfold f g
    rw [Escale,Escale]
    exact L.exact_product s
  refine ⟨f,g,L.valid_scale (L.valid_I s) _ (Real.sqrt_nonneg B),
    L.valid_scale (L.valid_I t) _ (Real.sqrt_nonneg A),?_,?_⟩
  · rw [vf,vg]
    exact add_pos (mul_pos ha hb) (mul_pos ha hb)
  rw [Vadd,fg,Econst,pr,vf,vg]
  ring

lemma upper {C : ℝ} (h : L.Bounds C) (s : Ω → Bool) : C ≤ 1-L.rho s := by
  obtain ⟨f,g,hf,hg,p,e⟩ := L.saturated s
  exact le_of_mul_le_mul_right ((h f g hf hg).trans_eq e.symm) p

theorem optimal {s : Ω → Bool} (hs : L.Balanced s) :
    IsGreatest {C | L.Bounds C} (1-L.rho s) :=
  ⟨L.lower hs,fun _ h => L.upper h s⟩

#print axioms saturated
#print axioms optimal
end Law
end Risk
