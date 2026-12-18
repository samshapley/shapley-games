module
public import Shapley.Uncertainty.Separation

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Risk.Law

/-!
# Equality in the sharp coefficient

Equality in the variance bound forces equality in three separate
inequalities. The supporting split must be best balanced. The two
support bounds have to be tight. At positive correlation parameter,
the variances must agree.
-/

section Algebra

private lemma products {a b c d : ℝ} (pa : 0 < a) (pb : 0 < b) (hu : a ≤ c)
    (hv : b ≤ d) (e : c*d ≤ a*b) : a = c ∧ b = d := by
  have u : a = c := hu.eq_or_lt.resolve_right (fun h =>
    e.not_gt ((mul_lt_mul_of_pos_right h pb).trans_le
      (mul_le_mul_of_nonneg_left hv (pa.le.trans hu))))
  have v : b = d := hv.eq_or_lt.resolve_right (fun h =>
    e.not_gt ((mul_lt_mul_of_pos_left h pa).trans_le
      (mul_le_mul_of_nonneg_right hu (pb.le.trans hv))))
  exact ⟨u,v⟩

lemma rigid {a b r x y u v : ℝ} (ha : 0 ≤ a) (p : 0 < 1-a) (q : 0 < 1-b)
    (pos : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) (sum : 0 < x+y)
    (hu : (1-a)*u^2 ≤ a*x) (hv : (1-b)*v^2 ≤ b*y)
    (best : a*b ≤ r^2*((1-a)*(1-b))) (bind : 2*(u*v) = r*(x+y)) :
    x = y ∧ (1-a)*u^2 = a*x ∧ (1-b)*v^2 = b*y ∧ a*b = r^2*((1-a)*(1-b)) := by
  have m := mul_le_mul hu hv (mul_nonneg q.le (sq_nonneg _)) (mul_nonneg ha hx)
  have n := mul_le_mul_of_nonneg_right best (mul_nonneg hx hy)
  have cs : (u*v)^2 ≤ r^2*(x*y) := by
    apply le_of_mul_le_mul_left _ (mul_pos p q)
    linarith only [m,n]
  have d : r^2 * (x-y)^2 = 0 := by
    have e := congrArg (fun a : ℝ => a^2) bind
    linarith only [e,cs,mul_nonneg (sq_nonneg r) (sq_nonneg (x-y))]
  have eq := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp d).resolve_left (pow_ne_zero _ pos.ne')))
  have uv : 0 < u*v := by linarith only [mul_pos pos sum,bind]
  have pu := mul_pos p (sq_pos_of_ne_zero (left_ne_zero_of_mul uv.ne'))
  have pv := mul_pos q (sq_pos_of_ne_zero (right_ne_zero_of_mul uv.ne'))
  have equality : (1-a)*u^2*((1-b)*v^2) = r^2*((1-a)*(1-b))*(x*y) := by
    have e : u*v = r*x := by rw [←eq] at bind; linarith
    calc
      _ = (1-a)*(1-b)*(u*v)^2 := by ring
      _ = _ := by rw [e,←eq]; ring
  have pair := products pu pv hu hv (by linarith only [n,equality])
  have both : 0 < x*y := by rw [←eq] at sum ⊢; exact mul_pos (by linarith) (by linarith)
  refine ⟨eq,pair.1,pair.2,?_⟩
  apply mul_right_cancel₀ both.ne'
  rw [←equality,pair.1,pair.2]
  ring

end Algebra

variable {Ω : Type} [Fintype Ω] {L : Law Ω} {s t : Ω → Bool} {f g : Ω → ℝ}

lemma balance_eq (hs : L.Balanced s) :
    L.Balanced t ↔ L.a t * L.b t = L.rho s ^ 2 * ((1-L.a t)*(1-L.b t)) := by
  have add := congrArg (fun u : ℝ => u^2) ((L.masses s).trans (L.masses t).symm)
  rw [rho_sq,div_mul_eq_mul_div,eq_div_iff (mul_pos (L.a1 s) (L.b1 s)).ne',
    denom,denom]
  constructor
  · intro ht
    have e : L.a t * L.b t = L.a s * L.b s := by linarith only [hs t,ht s,add]
    rw [e]
  intro e
  have prod : L.a t * L.b t = L.a s * L.b s := by
    apply mul_right_cancel₀ L.pos.ne'
    linarith only [e]
  intro u
  linarith only [add,prod,hs u]

lemma unique_atom (hs : L.Balanced s) (z : L.rho s = 0)
    {x y : Ω} (px : 0 < L.p x) (py : 0 < L.p y) (nx : x ≠ L.z) (ny : y ≠ L.z) :
    x = y := by
  by_contra ne
  let t := fun i => decide (i = x)
  have pa : 0 < L.a t := by
    have b := single_le_sum (f:=fun w => L.p w*L.I t w)
      (fun w _ => mul_nonneg (L.nonneg w) ((L.valid_I t).1 w)) (mem_univ x)
    exact lt_of_lt_of_le (by simpa [I,t,nx] using px) b
  have pb : 0 < L.b t := by
    have b := single_le_sum (f:=fun w => L.p w*L.I (flip t) w)
      (fun w _ => mul_nonneg (L.nonneg w) ((L.valid_I (flip t)).1 w)) (mem_univ y)
    exact lt_of_lt_of_le (by simpa [I,t,flip,ny,Ne.symm ne] using py) b
  have a := L.rho_max hs t
  rw [z] at a
  linarith [mul_pos pa pb]

lemma one_side (hs : L.Balanced s) (z : L.rho s = 0)
    (a : L.Fits t f) : L.Flat t f := by
  by_cases ex : ∃ i, 0 < L.p i ∧ i ≠ L.z ∧ L.I t i ≠ 0
  · obtain ⟨x,p,n,_⟩ := ex
    refine ⟨f x,?_⟩
    intro w hw
    by_cases e : L.I t w = 0
    · simp [a w hw e,e]
    have ne : w ≠ L.z := by rintro rfl; simp [I] at e
    have u : L.I t w = 1 := by unfold I at *; split_ifs at * <;> simp_all
    rw [u,mul_one,unique_atom hs z hw p ne n]
  refine ⟨0,?_⟩
  intro w hw
  rw [zero_mul]
  apply a w hw
  by_contra e
  exact ex ⟨w,hw,by rintro rfl; simp [I] at e,e⟩

theorem necessary_shape (hs : L.Balanced s) (hf : L.Valid f) (hg : L.Valid g)
    (sum : 0 < L.V f + L.V g) (h : L.Tight s f g) :
    ∃ t, L.Balanced t ∧ L.Flat t f ∧ L.Flat (flip t) g ∧
      (L.rho s = 0 ∨ L.V f = L.V g) := by
  obtain ⟨t,a,b⟩ := separated hs hf hg h
  rcases (L.rho0 s).eq_or_lt with z|p
  · refine ⟨t,(balance_eq hs).mpr ?_,one_side hs z.symm a,one_side hs z.symm b,.inl z.symm⟩
    exact le_antisymm (L.rho_max hs t)
      (by simpa [←z] using mul_nonneg (L.a0 t) (L.b0 t))
  have eq : 2*(L.E f*L.E g) = L.rho s*(L.V f + L.V g) := by
    rw [Tight,Vadd,cross_zero a b] at h
    linarith only [h]
  obtain ⟨variance,u,w,best⟩ :=
    rigid (L.a0 t) (L.a1 t) (L.b1 t) p (L.Vnonneg f) (L.Vnonneg g) sum
      (support_bound a) (support_bound b) (L.rho_max hs t) eq
  exact ⟨t,(balance_eq hs).mpr best,flat_of_tight a u,flat_of_tight b w,.inr variance⟩

#print axioms rigid
#print axioms necessary_shape
end Risk.Law
