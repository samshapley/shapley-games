module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
open MeasureTheory
noncomputable section
namespace Risk.Arrival

/-!
# Mixing over the uniform arrival time

We need two facts about integration on [0,1]. Monotone conditional
means are positively correlated, and the integral of a Bernoulli atom
is the factorial weight of its predecessor set.
-/

def I (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, f x

variable {f g : ℝ → ℝ}

lemma add (hf : Continuous f) (hg : Continuous g) :
    I (fun x => f x + g x) = I f + I g :=
  intervalIntegral.integral_add (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)

lemma const (c : ℝ) : I (fun _ => c) = c := by simp [I]

lemma mul (c : ℝ) (f : ℝ → ℝ) : I (fun x => c * f x) = c * I f :=
  intervalIntegral.integral_const_mul _ _

lemma mono (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ g x) : I f ≤ I g :=
  intervalIntegral.integral_mono_on zero_le_one (hf.intervalIntegrable 0 1)
    (hg.intervalIntegrable 0 1) h

theorem comonotone (hf : Continuous f) (hg : Continuous g)
    (u : MonotoneOn f (Set.Icc (0:ℝ) 1)) (v : MonotoneOn g (Set.Icc (0:ℝ) 1)) :
    I f * I g ≤ I (fun x => f x * g x) := by
  have fg : Continuous (fun x => f x * g x) := hf.mul hg
  have point (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      I g * f x + I f * g x ≤ f x*g x + I (fun y => f y*g y) := by
    have c : Continuous fun y => f x * g y := continuous_const.mul hg
    have d : Continuous fun y => g x * f y := continuous_const.mul hf
    have h : I (fun y => f x*g y + g x*f y) ≤ I (fun y => f x*g x + f y*g y) := by
      apply mono (c.add d) (continuous_const.add fg)
      intro y hy
      change f x*g y + g x*f y ≤ f x*g x + f y*g y
      rcases le_total x y with a|a
      · linarith only [mul_nonneg (sub_nonneg.mpr (u hx hy a)) (sub_nonneg.mpr (v hx hy a))]
      linarith only [mul_nonneg (sub_nonneg.mpr (u hy hx a)) (sub_nonneg.mpr (v hy hx a))]
    rw [add c d,mul,mul,add continuous_const fg,const] at h
    linarith
  have c : Continuous fun x => I g * f x := continuous_const.mul hf
  have d : Continuous fun x => I f * g x := continuous_const.mul hg
  have h : I (fun x => I g * f x + I f * g x) ≤
      I (fun x => f x*g x + I (fun y => f y*g y)) :=
    mono (c.add d) (fg.add continuous_const) point
  rw [add c d,mul,mul,add fg continuous_const,const] at h
  linarith

def atom (k l : ℕ) (t : ℝ) := t^k * (1-t)^l

lemma cont (k l : ℕ) : Continuous (atom k l) :=
  (continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)

lemma initial (k : ℕ) : I (atom k 0) = 1/((k:ℝ)+1) := by
  let d := fun t : ℝ => ((k:ℝ)+1)*atom k 0 t
  have c : Continuous d := continuous_const.mul (cont k 0)
  have deriv (x : ℝ) : HasDerivAt (fun y => y^(k+1)) (d x) x := by
    simpa [d,atom] using hasDerivAt_pow (k+1) x
  have e : I d = (1:ℝ)^(k+1) - (0:ℝ)^(k+1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv x) (c.intervalIntegrable 0 1)
  unfold d at e
  rw [mul,one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero] at e
  exact (eq_div_iff (by positivity)).mpr (by rw [mul_comm]; exact e)

/-- Integrate the derivative of x^(k+1) * (1-x)^(l+1). -/
lemma recurrence (k l : ℕ) :
    ((k:ℝ)+1)*I (atom k (l+1)) = ((l:ℝ)+1)*I (atom (k+1) l) := by
  let a := fun x => ((k:ℝ)+1)*atom k (l+1) x
  let b := fun x => ((l:ℝ)+1)*atom (k+1) l x
  have ca : Continuous a := continuous_const.mul (cont _ _)
  have cb : Continuous b := continuous_const.mul (cont _ _)
  have deriv (x : ℝ) : HasDerivAt (atom (k+1) (l+1)) (a x - b x) x := by
    have h := ((hasDerivAt_id' x).pow (k+1)).mul
      (((hasDerivAt_id' x).const_sub 1).pow (l+1))
    convert h using 1
    · rfl
    · simp only [a,b,atom,Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
      ring
  have e : (∫ x in (0:ℝ)..1, a x - b x) = atom (k+1) (l+1) 1 - atom (k+1) (l+1) 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv x)
      ((ca.sub cb).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_sub (ca.intervalIntegrable _ _) (cb.intervalIntegrable _ _)] at e
  have h : I a - I b = 0 := by simpa [I,atom] using e
  unfold a b at h
  rw [mul,mul] at h
  exact sub_eq_zero.mp h

theorem beta (k l : ℕ) :
    I (atom k l) = (k.factorial:ℝ)*l.factorial / (k+l+1).factorial := by
  induction l generalizing k with
  | zero =>
    rw [initial,Nat.add_zero,Nat.factorial_succ]
    have h : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
    simp only [Nat.factorial_zero,Nat.cast_one,Nat.cast_mul,Nat.cast_add]
    field_simp
  | succ l ih =>
    have e := recurrence k l
    rw [ih,show k+1+l+1 = k+(l+1)+1 by omega,Nat.factorial_succ k] at e
    apply mul_left_cancel₀ (by positivity : (k:ℝ)+1 ≠ 0)
    rw [e,Nat.factorial_succ l]
    push_cast
    ring

#print axioms beta
#print axioms comonotone
end Risk.Arrival
