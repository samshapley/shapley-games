module
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
noncomputable section

/-!
The Aumann–Shapley game under independent, measurable behavioral strategies.
Both players may use arbitrary probability measures. Histories have newest
action first. Chart tests measurability on every finite product of actions.
The return of a strategy is defined through its finite-horizon truncations.
-/
namespace BorelCompetition
open Filter Topology
structure Params where
  a : ℝ
  b : ℝ
  p : ℝ
  c : ℝ
  a0 : 0 < a
  a1 : a < 1
  b0 : 0 < b
  b1 : b < 1
  p0 : 0 < p
  c0 : 0 < c

/-- A menu of observable actions. Closedness is unnecessary. -/
structure Menu where
  actions : Set ℝ
  zero : 0 ∈ actions
  unit : ∀ y ∈ actions, 0 ≤ y ∧ y ≤ 1

def two : Menu where
  actions := {y | y = 0 ∨ y = 1}
  zero := Or.inl rfl
  unit := by
    intro y hy
    change y = 0 ∨ y = 1 at hy
    rcases hy with rfl | rfl <;> simp

def interval : Menu where
  actions := Set.Icc 0 1
  zero := ⟨le_rfl,zero_le_one⟩
  unit := fun _ hy => hy

abbrev Col (s : Menu) := {y : ℝ // y ∈ s.actions}
variable {s : Menu}
def L (s : Menu) : Col s := ⟨0, s.zero⟩
abbrev Hist (s : Menu) := List (Bool × Col s)

abbrev Val (s : Menu) := Hist s → ℝ

/-- Each fixed-length history built from measurable coordinates.
Constant histories can be used at any starting subgame. -/
inductive Chart {Ω : Type} [MeasurableSpace Ω] : (Ω → Hist s) → Prop where
  | const (h : Hist s) : Chart (fun _ => h)
  | cons {h : Ω → Hist s} {x : Ω → Bool} {y : Ω → Col s} :
      Chart h → Measurable x → Measurable y → Chart (fun z => (x z,y z) :: h z)

lemma Chart.pull {Ω Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Δ]
    {h : Ω → Hist s} (hh : Chart h) {f : Δ → Ω} (hf : Measurable f) :
    Chart (fun z => h (f z)) := by
  induction hh with
  | const h => exact .const h
  | cons _ hx hy ih => exact .cons ih (hx.comp hf) (hy.comp hf)

def Adapted {A : Type} [MeasurableSpace A] (v : Hist s → A) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {h : Ω → Hist s}, Chart h → Measurable (fun z => v (h z))

/-- A probability kernel on each finite public history space. -/
structure Strategy (s : Menu) (A : Type) [MeasurableSpace A] where
  law : Hist s → Measure A
  prob : ∀ h, IsProbabilityMeasure (law h)
  adapted : Adapted law

attribute [instance] Strategy.prob
abbrev Row (s : Menu) := Strategy s Bool
abbrev Column (s : Menu) := Strategy s (Col s)

def pureMove {A : Type} [MeasurableSpace A] (f : Hist s → A) (hf : Adapted f) :
    Strategy s A where
  law h := Measure.dirac (f h)
  prob _ := by infer_instance
  adapted := fun hh => Measure.measurable_dirac.comp (hf hh)

def always {A : Type} [MeasurableSpace A] (a : A) : Strategy s A :=
  pureMove (fun _ => a) (fun _ => measurable_const)

lemma mint {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    (μ : Ω → Measure A) (hm : Measurable μ) (hp : ∀ z, IsProbabilityMeasure (μ z))
    (f : Ω → A → ℝ) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun z => ∫ x, f z x ∂μ z) := by
  let κ : Kernel Ω A := ⟨μ,hm⟩
  let inst : IsMarkovKernel κ := ⟨hp⟩
  exact (hf.stronglyMeasurable.integral_kernel_prod_right (κ := κ) (f := f)).measurable

lemma abs_mean {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {f : A → ℝ} {K : ℝ} (hf : ∀ x, |f x| ≤ K) : |∫ x, f x ∂μ| ≤ K := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := K)
    (Eventually.of_forall fun x => by simpa using hf x)
  simpa using h

lemma mean_shift {A : Type} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {f g : A → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (r : ℝ) (h : ∀ x, f x ≤ g x + r) :
    (∫ x, f x ∂μ) ≤ (∫ x, g x ∂μ) + r := by
  have H := integral_mono hf (hg.add (integrable_const r)) h
  simpa only [Pi.add_apply, integral_add hg (integrable_const r), integral_const,
    probReal_univ, one_smul] using H

lemma mean_le {A : Type} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {f : A → ℝ} (hf : Integrable f μ) {r : ℝ} (h : ∀ x, f x ≤ r) :
    (∫ x, f x ∂μ) ≤ r := by
  simpa using integral_mono hf (integrable_const r) h

lemma le_mean {A : Type} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {f : A → ℝ} (hf : Integrable f μ) {r : ℝ} (h : ∀ x, r ≤ f x) :
    r ≤ ∫ x, f x ∂μ := by
  simpa using integral_mono (integrable_const r) hf h

lemma strict_mean {A : Type} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {f : A → ℝ} (hf : Integrable f μ) {r : ℝ} (h : ∀ᵐ x ∂μ, r < f x) :
    r < ∫ x, f x ∂μ := by
  have hle : (fun _ => r) ≤ᵐ[μ] f := h.mono fun _ hx => hx.le
  refine lt_of_le_of_ne (by simpa using integral_mono_ae (integrable_const r) hf hle) ?_
  intro he
  have almost := (integral_eq_iff_of_ae_le (integrable_const r) hf hle).mp (by simpa using he)
  obtain ⟨x,hx,hx'⟩ := (h.and almost).exists
  exact hx.ne hx'

def Bdd {H : Type} (v : H → ℝ) : Prop := ∃ K : ℝ, ∀ h, -K ≤ v h ∧ v h ≤ K
def Reg (v : Val s) : Prop := Adapted v ∧ Bdd v
lemma rconst (c : ℝ) : Reg (s := s) (fun _ => c) :=
  ⟨fun _ => measurable_const, |c|, fun _ => ⟨neg_abs_le c, le_abs_self c⟩⟩

abbrev Op (s : Menu) := Val s → Val s
def trunc (F : Op s) : ℕ → Val s
  | 0 => fun _ => 0
  | n+1 => F (trunc F n)

structure Disc (d : ℝ) (F : Op s) : Prop where
  reg : ∀ {v}, Reg v → Reg (F v)
  shift : ∀ {u v}, Reg u → Reg v → ∀ (r : ℝ), (∀ h, u h ≤ v h + r) →
    ∀ h, F u h ≤ F v h + d*r

lemma Disc.tr {F : Op s} {d : ℝ} (h : Disc d F) (n : ℕ) : Reg (trunc F n) := by
  induction n with
  | zero => exact rconst 0
  | succ n ih => exact h.reg ih

variable {S : Type}

/-- A deviation may pick any action now and any contingent strategy thereafter.
The quantification is over every history, including zero-probability histories. -/
def NoGain (F : S → Op s) (v : Val s) : Prop :=
  ∀ (h : Hist s) (first later : S) (ε : ℝ), 0 < ε →
    ∀ᶠ n in atTop, F first (trunc (F later) n) h ≤ v h + ε

structure Optimal (F : S → Op s) (play : S) (v : Val s) : Prop where
  bounded : Reg v
  recurs : ∀ h, F play v h = v h
  best : NoGain F v

section Discount
variable {d : ℝ} {F : Op s} {u v : Val s}

lemma small (hd : 0 < d) (hd' : d < 1) (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, d*(d^n*K) < ε := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hd.le hd').mul_const K).const_mul d
  exact h.eventually (gt_mem_nhds (by simpa using he : d*(0*K) < ε))

lemma above (hF : Disc d F) (rv : Reg v) (hv : ∀ h, F v h ≤ v h)
    {K : ℝ} (lo : ∀ h, -K ≤ v h) (n : ℕ) (h : Hist s) :
    trunc F n h ≤ v h + d^n*K := by
  induction n generalizing h with
  | zero => simp only [trunc, pow_zero, one_mul]; linarith [lo h]
  | succ n ih =>
    rw [trunc, pow_succ', mul_assoc]
    exact (hF.shift (hF.tr n) rv _ ih h).trans (add_le_add (hv h) le_rfl)

lemma below (hF : Disc d F) (ru : Reg u) (hu : ∀ h, u h ≤ F u h)
    {K : ℝ} (hi : ∀ h, u h ≤ K) (n : ℕ) (h : Hist s) :
    u h ≤ trunc F n h + d^n*K := by
  induction n generalizing h with
  | zero => simpa [trunc] using hi h
  | succ n ih =>
    rw [trunc, pow_succ', mul_assoc]
    exact (hu h).trans (hF.shift ru (hF.tr n) _ ih h)

lemma comparison (hd : 0 < d) (hd' : d < 1) (hF : Disc d F)
    (bu : Reg u) (bv : Reg v) (hu : ∀ h, u h ≤ F u h) (hv : ∀ h, F v h ≤ v h)
    (h : Hist s) : u h ≤ v h := by
  obtain ⟨K,hK⟩ := bu.2
  obtain ⟨L,hL⟩ := bv.2
  by_contra! bad
  obtain ⟨n,hn⟩ := (small hd hd' (L+K) (sub_pos.mpr bad)).exists
  have h1 := below hF bu hu (fun i => (hK i).2) (n+1) h
  have h2 := above hF bv hv (fun i => (hL i).1) (n+1) h
  rw [pow_succ'] at h1 h2
  linarith

/-- A bounded recursive payoff is the limit of the actual finite returns. -/
theorem converges (hd : 0 < d) (hd' : d < 1) (hF : Disc d F)
    (bv : Reg v) (fix : ∀ h, F v h = v h) (h : Hist s) :
    Tendsto (fun n => trunc F n h) atTop (𝓝 (v h)) := by
  obtain ⟨K,hK⟩ := bv.2
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one hd.le hd').mul_const K
  have a : Tendsto (fun _ : ℕ => v h) atTop (𝓝 (v h)) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using a.sub z :
    Tendsto (fun n : ℕ => v h - d^n*K) atTop (𝓝 (v h)))
    (by simpa using a.add z : Tendsto (fun n : ℕ => v h + d^n*K) atTop (𝓝 (v h))) ?_ ?_
  · intro n
    exact sub_le_iff_le_add.mpr (below hF bv (fun i => (fix i).ge) (fun i => (hK i).2) n h)
  · exact fun n => above hF bv (fun i => (fix i).le) (fun i => (hK i).1) n h

/-- One-step inequalities are necessary and sufficient against entire deviations. -/
theorem deviation_iff {T : S → Op s} {s₀ : S} (hd : 0 < d) (hd' : d < 1)
    (hT : ∀ t, Disc d (T t)) (bv : Reg v) (fix : ∀ h, T s₀ v h = v h) :
    NoGain T v ↔ ∀ t h, T t v h ≤ v h := by
  obtain ⟨K,hK⟩ := bv.2
  constructor
  · intro best t h
    by_contra! bad
    let e := (T t v h - v h)/2
    have he : 0 < e := by unfold e; linarith
    obtain ⟨n,hn,hsmall⟩ := ((best h t s₀ e he).and (small hd hd' K he)).exists
    have low := below (hT s₀) bv (fun i => (fix i).ge) (fun i => (hK i).2) n
    have := (hT t).shift bv ((hT s₀).tr n) _ low h
    unfold e at hn hsmall
    linarith
  · intro best h t w e he
    filter_upwards [small hd hd' K he] with n hn
    have high := above (hT w) bv (best w) (fun i => (hK i).1) n
    exact ((hT t).shift ((hT w).tr n) bv _ high h).trans (add_le_add (best t h) hn.le)
end Discount



def bit (x : Bool) : ℝ := if x then 1 else 0

structure Reward (s : Menu) where
  u : Bool → Col s → ℝ
  meas : Measurable (Function.uncurry u)
  bound : ∃ K : ℝ, ∀ x y, |u x y| ≤ K

variable (g : Params)
def uI (s : Menu) : Reward s where
  u x y := bit x - g.p*y.val
  meas := ((measurable_of_finite bit).comp measurable_fst).sub (measurable_const.mul (measurable_subtype_coe.comp measurable_snd))
  bound := by
    refine ⟨1 + g.p, fun x y => abs_le.mpr ?_⟩
    have low := mul_nonneg g.p0.le (s.unit _ y.property).1
    have hi := mul_le_mul_of_nonneg_left (s.unit _ y.property).2 g.p0.le
    cases x <;> simp only [bit, Bool.false_eq_true, ite_false, ite_true] <;>
      constructor <;> linarith [g.p0]

def uII (s : Menu) : Reward s where
  u x y := 1 - bit x - g.c*y.val
  meas := (measurable_const.sub ((measurable_of_finite bit).comp measurable_fst)).sub
    (measurable_const.mul (measurable_subtype_coe.comp measurable_snd))
  bound := by
    refine ⟨1 + g.c, fun x y => abs_le.mpr ?_⟩
    have low := mul_nonneg g.c0.le (s.unit _ y.property).1
    have hi := mul_le_mul_of_nonneg_left (s.unit _ y.property).2 g.c0.le
    cases x <;> simp only [bit, Bool.false_eq_true, ite_false, ite_true] <;>
      constructor <;> linarith [g.c0]

def Q (d : ℝ) (u : Reward s) (X : Row s) (v : Val s) (h : Hist s) (y : Col s) :=
  ∫ x, u.u x y + d*v ((x,y)::h) ∂X.law h

def step (d : ℝ) (u : Reward s) (X : Row s) (Y : Column s) : Op s :=
  fun v h => ∫ y, Q d u X v h y ∂Y.law h

section
variable (d : ℝ) (u : Reward s) (X : Row s) {v : Val s}

lemma measQ (rv : Reg v) {Ω : Type} [MeasurableSpace Ω]
    {h : Ω → Hist s} {y : Ω → Col s} (hh : Chart h) (hy : Measurable y) :
    Measurable (fun z => Q d u X v (h z) (y z)) := by
  refine mint (fun z => X.law (h z)) (X.adapted hh) (fun _ => X.prob _)
    (fun z x => u.u x (y z) + d*v ((x,y z)::h z)) ?_
  exact (u.meas.comp (measurable_snd.prodMk (hy.comp measurable_fst))).add
    (measurable_const.mul (rv.1 (.cons (hh.pull measurable_fst) measurable_snd
      (hy.comp measurable_fst))))

lemma bQ (rv : Reg v) : ∃ K : ℝ, ∀ h y, |Q d u X v h y| ≤ K := by
  obtain ⟨M,hM⟩ := u.bound
  obtain ⟨K,hK⟩ := rv.2
  refine ⟨M + |d| * K,fun h y => abs_mean _ (fun x => ?_)⟩
  refine (abs_add_le _ _).trans (add_le_add (hM _ _) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (hK _)) (abs_nonneg _)

lemma intQ (rv : Reg v) (h : Hist s) (Y : Column s) :
    Integrable (Q d u X v h) (Y.law h) := by
  obtain ⟨K,hK⟩ := bQ d u X rv
  have hm : Measurable (Q d u X v h) := measQ d u X rv (.const h) measurable_id
  exact Integrable.of_bound hm.aestronglyMeasurable K
    (Eventually.of_forall fun y => by simpa using hK h y)
end

lemma disc_step {d : ℝ} (hd : 0 < d) (u : Reward s) (X : Row s) (Y : Column s) :
    Disc d (step d u X Y) := by
  constructor
  · intro v rv
    constructor
    · intro Ω i h hh
      exact mint (fun z => Y.law (h z)) (Y.adapted hh) (fun _ => Y.prob _)
        (fun z y => Q d u X v (h z) y)
        (measQ d u X rv (hh.pull measurable_fst) measurable_snd)
    · obtain ⟨K,hK⟩ := bQ d u X rv
      exact ⟨K,fun h => abs_le.mp (abs_mean (Y.law h) (hK h))⟩
  · intro v w rv rw r h i
    refine mean_shift (intQ d u X rv i Y) (intQ d u X rw i Y) _ (fun y => ?_)
    unfold Q
    apply mean_shift Integrable.of_finite Integrable.of_finite
    intro x
    linarith [mul_le_mul_of_nonneg_left (h ((x,y)::i)) hd.le]

def FI (Y : Column s) (X : Row s) := step g.a (uI g s) X Y
def FII (X : Row s) (Y : Column s) := step g.b (uII g s) X Y
lemma discI (Y : Column s) (X : Row s) : Disc g.a (FI g Y X) := disc_step g.a0 _ X Y
lemma discII (X : Row s) (Y : Column s) : Disc g.b (FII g X Y) := disc_step g.b0 _ X Y

def path (s : Menu) : ℕ → Hist s
  | 0 => []
  | n+1 => (false,L s)::path s n

def OnPath (X : Row s) (Y : Column s) : Prop :=
  ∀ n, X.law (path s n) = Measure.dirac false ∧ Y.law (path s n) = Measure.dirac (L s)

def Sustainable (s : Menu) : Prop :=
  ∃ (X : Row s) (Y : Column s) (v w : Val s),
    Optimal (FI g Y) X v ∧ Optimal (FII g X) Y w ∧ OnPath X Y

def rent (d : ℝ) := 1/(1-d)
lemma rent_eq {d : ℝ} (hd : d < 1) : 1+d*rent d = rent d := by
  have ne := (sub_pos.mpr hd).ne'
  unfold rent
  field_simp
  ring



lemma col_bounds {X : Row s} {Y : Column s} {w : Val s}
    (hw : Optimal (FII g X) Y w) (h : Hist s) : 0 ≤ w h ∧ w h ≤ rent g.b := by
  have best := (deviation_iff g.b0 g.b1 (discII g X) hw.bounded hw.recurs).mp hw.best
  constructor
  · refine comparison g.b0 g.b1 (discII g X (always (L s))) (rconst 0)
      hw.bounded ?_ (best _) h
    intro i
    simp only [FII, step, always, pureMove, integral_dirac, Q]
    apply le_mean Integrable.of_finite
    intro x
    cases x <;> simp [bit,uII,L]
  · refine comparison g.b0 g.b1 (discII g X Y) hw.bounded (rconst (rent g.b))
      (fun i => (hw.recurs i).ge) ?_ h
    intro i
    apply mean_le (intQ g.b (uII g s) X (rconst (rent g.b)) i Y)
    intro y
    unfold Q
    apply mean_le Integrable.of_finite
    intro x
    have hp := mul_nonneg g.c0.le (s.unit _ y.property).1
    have hb : 0 ≤ bit x := by cases x <;> simp [bit]
    simp only [uII]
    linarith [rent_eq g.b1]

lemma root_zero {X : Row s} {Y : Column s} {v : Val s}
    (hv : Optimal (FI g Y) X v) (pathOK : OnPath X Y) : v [] = 0 := by
  have hz : ∀ n k, trunc (FI g Y X) n (path s k) = 0 := by
    intro n
    induction n with
    | zero => intro k; rfl
    | succ n ih =>
      intro k
      rw [trunc]
      change (∫ y, Q g.a (uI g s) X (trunc (FI g Y X) n) (path s k) y
        ∂Y.law (path s k)) = 0
      rw [(pathOK k).2, integral_dirac, Q, (pathOK k).1, integral_dirac]
      have H := ih (k+1)
      rw [path] at H
      rw [H]
      simp [bit,L,uI]
  have H := converges g.a0 g.a1 (discI g Y X) hv.bounded hv.recurs (path s 0)
  simp only [hz] at H
  exact tendsto_nhds_unique H tendsto_const_nhds

/-- An equilibrium distribution is concentrated on credible intensities,
even when every singleton has probability zero. -/
lemma credible {X : Row s} {Y : Column s} {w : Val s}
    (hw : Optimal (FII g X) Y w) (h : Hist s) :
    ∀ᵐ y ∂Y.law h, g.c*y.val ≤ g.b*rent g.b := by
  let q := Q g.b (uII g s) X w h
  have best : ∀ y, q y ≤ w h := by
    intro y
    have H := (deviation_iff g.b0 g.b1 (discII g X) hw.bounded hw.recurs).mp hw.best
      (always y) h
    simpa only [FII, step, always, pureMove, integral_dirac] using H
  have eq : (∫ y, q y ∂Y.law h) = w h := hw.recurs h
  have ae : q =ᵐ[Y.law h] (fun _ => w h) :=
    (integral_eq_iff_of_ae_le (intQ g.b (uII g s) X hw.bounded h Y) (integrable_const _)
      (Eventually.of_forall best)).mp (by simpa using eq)
  filter_upwards [ae] with y hy
  change q y = w h at hy
  have hh : q y ≤ q (L s) + (g.b*rent g.b - g.c*y.val) := by
    unfold q Q
    apply mean_shift Integrable.of_finite Integrable.of_finite
    intro x
    have h1 := mul_le_mul_of_nonneg_left (col_bounds g hw ((x,y)::h)).2 g.b0.le
    have h2 := mul_nonneg g.b0.le (col_bounds g hw ((x,L s)::h)).1
    simp only [uII, show (L s).val = 0 by rfl]
    linarith
  linarith [best (L s)]

lemma necessary (h : Sustainable g s) :
    ∃ y : Col s, 1 ≤ g.a*g.p*y.val ∧ g.c*y.val ≤ g.b*rent g.b := by
  obtain ⟨X,Y,v,w,hv,hw,hpath⟩ := h
  by_contra missing
  let k := -(1/g.a)
  have hk : g.a*k = -1 := by
    unfold k
    rw [mul_neg, mul_one_div, div_self g.a0.ne']
  let B : Row s := always true
  have best := (deviation_iff g.a0 g.a1 (discI g Y) hv.bounded hv.recurs).mp hv.best B
  have strict : ∀ i, k < FI g Y B (fun _ => k) i := by
    intro i
    apply strict_mean (intQ g.a (uI g s) B (rconst k) i Y)
    filter_upwards [credible g hw i] with y hy
    have lt : g.a*g.p*y.val < 1 := lt_of_not_ge (fun hge => missing ⟨y,hge,hy⟩)
    simp only [Q, B, always, pureMove, integral_dirac, uI, bit, ite_true, hk]
    apply lt_of_mul_lt_mul_left _ g.a0.le
    linarith
  have hold := comparison g.a0 g.a1 (discI g Y B) (rconst k) hv.bounded
    (fun i => (strict i).le) best
  have stiff : ∀ i, k < v i := by
    intro i
    have weak := (discI g Y B).shift (rconst k) hv.bounded 0 (by simpa using hold) i
    rw [mul_zero, add_zero] at weak
    exact (strict i).trans_le (weak.trans (best i))
  have ho := best []
  have hy : Y.law [] = Measure.dirac (L s) := (hpath 0).2
  simp only [FI, step, B, hy, Q, always, pureMove, integral_dirac, uI, bit, ite_true,
    root_zero g hv hpath, show (L s).val = 0 by rfl] at ho
  linarith [mul_lt_mul_of_pos_left (stiff [(true,L s)]) g.a0]


inductive State where
  | agreement | response | exit
  deriving DecidableEq
open State

def row : State → Bool
  | agreement | response => false
  | exit => true

variable (m : Col s)
def col : State → Col s
  | agreement | exit => L s
  | response => m

open Classical in
def nextState (q : State) (x : Bool) (y : Col s) : State :=
  match q with
  | exit => exit
  | _ => if y = col m q then (if x then response else agreement) else exit

def state : Hist s → State
  | [] => agreement
  | (x,y)::h => nextState m (state h) x y


open Classical in
/-- Any readout of the finite public state is measurable. This proof
also checks the simultaneous-deviation branch of the transition. -/
lemma state_adapt {A : Type} [MeasurableSpace A] (f : State → A) :
    Adapted (fun h => f (state m h)) := by
  intro Ω inst h hh
  induction hh generalizing A with
  | const _ => exact measurable_const
  | @cons h x y hh hx hy ih =>
    have ex : MeasurableSet {z | state m (h z) = exit} := by
      have hm := ih (fun q => decide (q = exit))
      have H := hm (measurableSet_singleton true)
      change MeasurableSet {z | decide (state m (h z) = exit) = true} at H
      simpa only [decide_eq_true_eq] using H
    have ok : MeasurableSet {z | y z = col m (state m (h z))} :=
      measurableSet_eq_fun hy (ih (col m))
    have hm : Measurable (fun z => if state m (h z) = exit then f exit
        else if y z = col m (state m (h z)) then
          f (if x z then response else agreement) else f exit) :=
      Measurable.ite ex measurable_const (Measurable.ite ok
        ((measurable_of_finite (fun b : Bool => f (if b then response else agreement))).comp hx)
        measurable_const)
    convert hm using 1
    funext z
    change f (nextState m (state m (h z)) (x z) (y z)) = _
    cases state m (h z) <;> simp [nextState, apply_ite f]

def playI : Row s := pureMove (fun h => row (state m h)) (state_adapt m row)
def playII : Column s := pureMove (fun h => col m (state m h)) (state_adapt m (col m))

def valueI : State → ℝ
  | agreement => 0
  | response => -(g.p*m.val)
  | exit => rent g.a

def valueII : State → ℝ
  | agreement => rent g.b
  | response => rent g.b - g.c*m.val
  | exit => 0

lemma bstates (f : State → ℝ) : Reg (fun h => f (state m h)) := by
  let K := |f agreement| + |f response| + |f exit|
  refine ⟨state_adapt m f, K, fun h => abs_le.mp ?_⟩
  change |f (state m h)| ≤ K
  unfold K
  cases state m h <;> linarith [abs_nonneg (f agreement), abs_nonneg (f response),
    abs_nonneg (f exit)]

lemma obeyI (q : State) :
    bit (row q) - g.p*(col m q).val +
      g.a*valueI g m (nextState m q (row q) (col m q)) = valueI g m q := by
  cases q <;> simp [row, bit, nextState, col, L, valueI, rent_eq g.a1]

lemma obeyII (q : State) :
    1 - bit (row q) - g.c*(col m q).val +
      g.b*valueII g m (nextState m q (row q) (col m q)) = valueII g m q := by
  cases q <;> simp [row, bit, nextState, col, L, valueII] <;> linarith [rent_eq g.b1]

lemma testI (hp : 1 ≤ g.a*g.p*m.val) (q : State) (x : Bool) :
    bit x - g.p*(col m q).val +
      g.a*valueI g m (nextState m q x (col m q)) ≤ valueI g m q := by
  cases q <;> cases x <;> simp [bit, nextState, col, L, valueI] <;>
    linarith [rent_eq g.a1]

lemma testII (hc : g.c*m.val ≤ g.b*rent g.b) (q : State) (y : Col s) :
    1 - bit (row q) - g.c*y.val +
      g.b*valueII g m (nextState m q (row q) y) ≤ valueII g m q := by
  by_cases hy : y = col m q
  · rw [hy]; exact (obeyII g m q).le
  have hcy := mul_nonneg g.c0.le (s.unit _ y.property).1
  have hb := mul_nonneg g.b0.le (div_nonneg zero_le_one (sub_nonneg.mpr g.b1.le))
  cases q <;> simp only [nextState, ite_eq_right hy, row, bit, valueII] <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    unfold rent at * <;> linarith [show 1+g.b*(1/(1-g.b)) = 1/(1-g.b) from rent_eq g.b1]



lemma prescribed (hp : 1 ≤ g.a*g.p*m.val) (hc : g.c*m.val ≤ g.b*rent g.b) :
    Optimal (FI g (playII m)) (playI m) (fun h => valueI g m (state m h)) ∧
    Optimal (FII g (playI m)) (playII m) (fun h => valueII g m (state m h)) ∧
    OnPath (playI m) (playII m) := by
  let X := playI m
  let Y := playII m
  let v : Val s := fun h => valueI g m (state m h)
  let w : Val s := fun h => valueII g m (state m h)
  have bv : Reg v := bstates m _
  have bw : Reg w := bstates m _
  have hv : ∀ h, FI g Y X v h = v h := by
    intro h
    simp only [FI, step, Q, X, Y, playI, playII, pureMove, integral_dirac]
    exact obeyI g m (state m h)
  have hw : ∀ h, FII g X Y w h = w h := by
    intro h
    simp only [FII, step, Q, X, Y, playI, playII, pureMove, integral_dirac]
    exact obeyII g m (state m h)
  refine ⟨⟨bv,hv,?_⟩,⟨bw,hw,?_⟩,?_⟩
  · apply (deviation_iff g.a0 g.a1 (discI g Y) bv hv).mpr
    intro Z h
    simp only [FI, step, Q, Y, playII, pureMove, integral_dirac]
    exact mean_le Integrable.of_finite (testI g m hp (state m h))
  · apply (deviation_iff g.b0 g.b1 (discII g X) bw hw).mpr
    intro Z h
    apply mean_le (intQ g.b (uII g s) X bw h Z)
    intro y
    simp only [Q, X, playI, pureMove, integral_dirac]
    exact testII g m hc (state m h) y
  · intro n
    have ha : state m (path s n) = agreement := by
      induction n with
      | zero => rfl
      | succ n ih => simp [path, state, ih, nextState, col]
    simp [playI,playII,pureMove,ha,row,col]

lemma implement (hp : 1 ≤ g.a*g.p*m.val) (hc : g.c*m.val ≤ g.b*rent g.b) :
    Sustainable g s :=
  ⟨_,_,_,_,prescribed g m hp hc⟩

/-- The common theorem for arbitrary menus of intensities. -/
theorem menu (s : Menu) : Sustainable g s ↔
    ∃ y ∈ s.actions, 1/(g.a*g.p) ≤ y ∧ y ≤ (g.b/(1-g.b))/g.c := by
  have ap := mul_pos g.a0 g.p0
  have r : g.b*rent g.b = g.b/(1-g.b) := by unfold rent; ring
  constructor
  · intro h
    obtain ⟨y,hp,hc⟩ := necessary g h
    refine ⟨y.val,y.property,(div_le_iff₀ ap).mpr ?_,(le_div_iff₀ g.c0).mpr ?_⟩
    · rw [mul_comm]; exact hp
    · rw [mul_comm, ← r]; exact hc
  · rintro ⟨y,hy,hp,hc⟩
    apply implement g (⟨y,hy⟩ : Col s)
    · rw [mul_comm]; exact (div_le_iff₀ ap).mp hp
    · rw [mul_comm, r]; exact (le_div_iff₀ g.c0).mp hc

theorem binary : Sustainable g two ↔ 1 ≤ g.a*g.p ∧ g.c ≤ g.b/(1-g.b) := by
  have r : g.b*rent g.b = g.b/(1-g.b) := by unfold rent; ring
  constructor
  · intro eq
    obtain ⟨y,hp,hc⟩ := necessary g eq
    have hy : y.val = 0 ∨ y.val = 1 := y.property
    rcases hy with z|one
    · norm_num [z] at hp
    · rw [one,mul_one] at hp hc
      exact ⟨hp,hc.trans_eq r⟩
  · rintro ⟨hp,hc⟩
    let one : Col two := ⟨1, Or.inr rfl⟩
    apply implement g one
    · simpa [one] using hp
    · simpa [one,r] using hc

theorem scaled : Sustainable g interval ↔ 1 ≤ g.a*g.p ∧ g.c/g.p ≤ g.a*g.b/(1-g.b) := by
  have pos := g.p0
  have h : g.c/g.p ≤ g.a*g.b/(1-g.b) ↔ g.c ≤ g.a*g.p*(g.b*rent g.b) := by
    rw [div_le_iff₀ pos]
    unfold rent
    exact iff_of_eq (congrArg (fun t : ℝ => g.c ≤ t) (by ring))
  rw [h]
  have ap := mul_pos g.a0 g.p0
  constructor
  · intro eq
    obtain ⟨y,hp,hc⟩ := necessary g eq
    have hi := (interval.unit _ y.property).2
    constructor
    · exact hp.trans (by simpa using mul_le_mul_of_nonneg_left hi ap.le)
    · linarith [mul_le_mul_of_nonneg_left hp g.c0.le, mul_le_mul_of_nonneg_left hc ap.le]
  · rintro ⟨hp,hc⟩
    let m : Col interval := ⟨1/(g.a*g.p), (div_pos zero_lt_one ap).le,
      (div_le_iff₀ ap).mpr (by simpa using hp)⟩
    apply implement g m
    · change 1 ≤ g.a*g.p*(1/(g.a*g.p))
      rw [mul_one_div, div_self ap.ne']
    · change g.c*(1/(g.a*g.p)) ≤ _
      rw [mul_one_div, div_le_iff₀ ap, mul_comm (g.b*rent g.b)]
      exact hc



/-! ## Payoffs defined independently of optimality -/

def payoff (F : Op s) (h : Hist s) : ℝ :=
  limUnder atTop (fun n => trunc F n h)

section Limits
variable {F G : Op s} {d : ℝ}

lemma increments (hF : Disc d F) :
    ∃ C : ℝ, ∀ h n, dist (trunc F n h) (trunc F (n+1) h) ≤ C * d^n := by
  obtain ⟨C,hC⟩ := (hF.tr 1).2
  use C
  intro h n
  induction n generalizing h with
  | zero =>
    rw [pow_zero, mul_one, show trunc F 0 h = 0 by rfl, dist_zero_left, Real.norm_eq_abs]
    exact abs_le.mpr (hC h)
  | succ n ih =>
    have e : ∀ h, - (C*d^n) ≤ trunc F n h - trunc F (n+1) h ∧
        trunc F n h - trunc F (n+1) h ≤ C*d^n := by
      intro j
      exact abs_le.mp (by simpa only [Real.dist_eq] using ih j)
    have a := hF.shift (hF.tr n) (hF.tr (n+1)) (C*d^n)
      (fun j => by linarith [(e j).2]) h
    have b := hF.shift (hF.tr (n+1)) (hF.tr n) (C*d^n)
      (fun j => by linarith [(e j).1]) h
    change dist (F (trunc F n) h) (F (trunc F (n+1)) h) ≤ _
    rw [Real.dist_eq,abs_le,pow_succ]
    constructor <;> linarith

theorem payoff_limit (hd : d < 1) (hF : Disc d F) (h : Hist s) :
    Tendsto (fun n => trunc F n h) atTop (𝓝 (payoff F h)) := by
  obtain ⟨C,hC⟩ := increments hF
  apply tendsto_nhds_limUnder
  exact cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (f := fun n => trunc F n h) d C hd (hC h))

lemma reg_payoff (hd : d < 1) (hF : Disc d F) : Reg (payoff F) := by
  constructor
  · intro Ω inst h hh
    exact measurable_of_tendsto_metrizable
      (f := fun n z => trunc F n (h z)) (fun n => (hF.tr n).1 hh)
      (tendsto_pi_nhds.mpr fun z => payoff_limit hd hF (h z))
  · obtain ⟨C,hC⟩ := increments hF
    refine ⟨C/(1-d),fun h => abs_le.mp ?_⟩
    have H := dist_le_of_le_geometric_of_tendsto₀ d C hd (hC h) (payoff_limit hd hF h)
    simpa only [trunc, dist_zero_left, Real.norm_eq_abs] using H

lemma first_limit (hd : d < 1) (hF : Disc d F) (hG : Disc d G) (h : Hist s) :
    Tendsto (fun n => G (trunc F n) h) atTop (𝓝 (G (payoff F) h)) := by
  obtain ⟨C,hC⟩ := increments hF
  let r := fun n : ℕ => C * d^n / (1-d)
  have z : Tendsto (fun n => d*r n) atTop (𝓝 0) := by
    have nd : 0 ≤ d := by
      have j := hF.shift (rconst 0) (rconst 0) 1 (fun _ => by norm_num) h
      linarith
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one nd hd).const_mul C).div_const
      (1-d)).const_mul d
  have a : Tendsto (fun _ : ℕ => G (payoff F) h) atTop (𝓝 (G (payoff F) h)) :=
    tendsto_const_nhds
  have e (n : ℕ) (j : Hist s) :
      -r n ≤ trunc F n j - payoff F j ∧ trunc F n j - payoff F j ≤ r n := by
    rw [← abs_le, ← Real.dist_eq]
    exact dist_le_of_le_geometric_of_tendsto d C hd (hC j) (payoff_limit hd hF j) n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using a.sub z :
    Tendsto (fun n => G (payoff F) h - d*r n) atTop (𝓝 (G (payoff F) h)))
    (by simpa using a.add z :
    Tendsto (fun n => G (payoff F) h + d*r n) atTop (𝓝 (G (payoff F) h))) ?_ ?_
  · intro n
    exact sub_le_iff_le_add.mpr (hG.shift (reg_payoff hd hF) (hF.tr n) (r n)
      (fun j => by linarith [(e n j).1]) h)
  · exact fun n => hG.shift (hF.tr n) (reg_payoff hd hF) (r n)
      (fun j => by linarith [(e n j).2]) h

theorem payoff_recurs (hd : d < 1) (hF : Disc d F) (h : Hist s) :
    F (payoff F) h = payoff F h :=
  tendsto_nhds_unique (first_limit hd hF hF h)
    ((payoff_limit hd hF h).comp (tendsto_add_atTop_nat 1))
end Limits



/-- Use one kernel at the specified date and a second at all other dates. -/
def splice {A : Type} [MeasurableSpace A] (k : ℕ) (X W : Strategy s A) :
    Strategy s A where
  law h := if h.length = k then X.law h else W.law h
  prob h := by split <;> infer_instance
  adapted := by
    intro Ω inst h hh
    have fixed : ∃ n, ∀ z, (h z).length = n := by
      induction hh with
      | const i => exact ⟨i.length, fun _ => rfl⟩
      | cons _ _ _ ih =>
        obtain ⟨n,hn⟩ := ih
        exact ⟨n+1,fun z => by simp [hn]⟩
    obtain ⟨n,hn⟩ := fixed
    simp only [hn]
    by_cases e : n = k
    · simpa only [ite_eq_left e] using X.adapted hh
    · simpa only [ite_eq_right e] using W.adapted hh

def LocalAt {A : Type} [MeasurableSpace A] (T : Strategy s A → Op s) : Prop :=
  ∀ (Z W : Strategy s A) (u v : Val s) (h : Hist s), Z.law h = W.law h →
    (∀ x y, u ((x,y)::h) = v ((x,y)::h)) → T Z u h = T W v h

lemma localI (Y : Column s) : LocalAt (FI g Y) := by
  intro Z W u v h e E
  simp only [FI,step,Q,e,E]

lemma localII (X : Row s) : LocalAt (FII g X) := by
  intro Z W u v h e E
  simp only [FII,step,Q,e,E]

lemma splice_return {A : Type} [MeasurableSpace A] {T : Strategy s A → Op s}
    (locality : LocalAt T) (Z W : Strategy s A) (h : Hist s) (n : ℕ) :
    trunc (T (splice h.length Z W)) (n+1) h = T Z (trunc (T W) n) h := by
  have tail : ∀ j, ∀ i : Hist s, h.length < i.length →
      trunc (T (splice h.length Z W)) j i = trunc (T W) j i := by
    intro j
    induction j with
    | zero => intros; rfl
    | succ j ih =>
      intro i hi
      rw [trunc,trunc]
      exact locality _ _ _ _ i (by simp [splice,hi.ne']) (fun x y =>
        ih _ (by simpa only [List.length_cons] using hi.trans (Nat.lt_succ_self i.length)))
  rw [trunc]
  exact locality _ _ _ _ h (by simp [splice]) (fun x y => tail n _ (by simp))

/-- This is just the payoff comparison against every single alternative
strategy, starting at every public history. -/
def Best {A : Type} [MeasurableSpace A] (T : Strategy s A → Op s) (X : Strategy s A) :=
  ∀ (Z : Strategy s A) (h : Hist s), payoff (T Z) h ≤ payoff (T X) h

lemma best_iff {A : Type} [MeasurableSpace A] {T : Strategy s A → Op s}
    {d : ℝ} (hd : 0 < d) (hd' : d < 1) (hT : ∀ X, Disc d (T X))
    (locality : LocalAt T) (X : Strategy s A) :
    Best T X ↔ ∃ v, Optimal T X v := by
  constructor
  · intro best
    have r := reg_payoff hd' (hT X)
    have fix := payoff_recurs hd' (hT X)
    refine ⟨payoff (T X),r,fix,(deviation_iff hd hd' hT r fix).mpr ?_⟩
    intro Z h
    have he : T Z (payoff (T X)) h = payoff (T (splice h.length Z X)) h := by
      apply tendsto_nhds_unique (first_limit hd' (hT X) (hT Z) h)
      have lim := (payoff_limit hd' (hT (splice h.length Z X)) h).comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def,splice_return locality] using lim
    rw [he]
    exact best _ h
  · rintro ⟨v,hv⟩ Z h
    have bound := (deviation_iff hd hd' hT hv.bounded hv.recurs).mp hv.best Z
    have he : payoff (T X) h = v h := tendsto_nhds_unique (payoff_limit hd' (hT X) h)
      (converges hd hd' (hT X) hv.bounded hv.recurs h)
    rw [he]
    exact comparison hd hd' (hT Z) (reg_payoff hd' (hT Z)) hv.bounded
      (fun i => (payoff_recurs hd' (hT Z) i).ge) bound h

/-- No recursive values, regularity assumption on values, or one-shot
restriction occurs in this statement of subgame perfection. -/
def Cooperation (s : Menu) : Prop :=
  ∃ (X : Row s) (Y : Column s), OnPath X Y ∧ Best (FI g Y) X ∧ Best (FII g X) Y

theorem equivalent (s : Menu) : Cooperation g s ↔ Sustainable g s := by
  constructor
  · rintro ⟨X,Y,pathok,hx,hy⟩
    obtain ⟨v,hv⟩ := (best_iff g.a0 g.a1 (discI g Y) (localI g Y) X).mp hx
    obtain ⟨w,hw⟩ := (best_iff g.b0 g.b1 (discII g X) (localII g X) Y).mp hy
    exact ⟨X,Y,v,w,hv,hw,pathok⟩
  · rintro ⟨X,Y,v,w,hv,hw,pathok⟩
    exact ⟨X,Y,pathok,(best_iff g.a0 g.a1 (discI g Y) (localI g Y) X).mpr ⟨v,hv⟩,
      (best_iff g.b0 g.b1 (discII g X) (localII g X) Y).mpr ⟨w,hw⟩⟩

theorem criterion (s : Menu) : Cooperation g s ↔
    ∃ y ∈ s.actions, 1/(g.a*g.p) ≤ y ∧ y ≤ (g.b/(1-g.b))/g.c :=
  (equivalent g s).trans (menu g s)

theorem binary_game : Cooperation g two ↔ 1 ≤ g.a*g.p ∧ g.c ≤ g.b/(1-g.b) :=
  (equivalent g two).trans (binary g)

theorem scaled_game : Cooperation g interval ↔
    1 ≤ g.a*g.p ∧ g.c/g.p ≤ g.a*g.b/(1-g.b) :=
  (equivalent g interval).trans (scaled g)

#print axioms payoff_limit
#print axioms payoff_recurs
#print axioms credible
#print axioms equivalent
#print axioms criterion
#print axioms binary_game
#print axioms scaled_game
end BorelCompetition
