module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
/-!
Aumann and Shapley, Long-Term Competition, §5 and the note on p. 409.
Lean 4.35.0, mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
Expected payoffs have first weight one. Histories are newest first.
A lottery is a finite tree of binary mixtures with arbitrary real weights.
This includes all behavioral actions of the original binary game.
-/
noncomputable section
open Filter Topology
namespace Competition

/-- An n-stage return computed backwards with terminal payoff zero. -/
def trunc {H : Type} (F : (H → ℝ) → H → ℝ) : ℕ → H → ℝ
  | 0 => fun _ => 0
  | n+1 => F (trunc F n)

variable {H S : Type}
abbrev Op (H : Type) := (H → ℝ) → H → ℝ

def Disc (d : ℝ) (F : Op H) : Prop :=
  ∀ (u v : H → ℝ) (r : ℝ), (∀ h, u h ≤ v h + r) → ∀ h, F u h ≤ F v h + d*r

def Bdd (v : H → ℝ) : Prop := ∃ K : ℝ, ∀ h, -K ≤ v h ∧ v h ≤ K

/-- A deviation may pick any action now and any contingent strategy thereafter.
The quantification is over every history, including zero-probability histories. -/
def NoGain (F : S → Op H) (v : H → ℝ) : Prop :=
  ∀ (h : H) (first later : S) (ε : ℝ), 0 < ε →
    ∀ᶠ n in atTop, F first (trunc (F later) n) h ≤ v h + ε

structure Optimal (F : S → Op H) (s : S) (v : H → ℝ) : Prop where
  bounded : Bdd v
  recurs : ∀ h, F s v h = v h
  best : NoGain F v

section Discount
variable {d : ℝ} {F : Op H} {u v : H → ℝ}

lemma small (hd : 0 < d) (hd' : d < 1) (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, d*(d^n*K) < ε := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hd.le hd').mul_const K).const_mul d
  exact h.eventually (gt_mem_nhds (by simpa using he : d*(0*K) < ε))

lemma above (hF : Disc d F) (hv : ∀ h, F v h ≤ v h)
    {K : ℝ} (lo : ∀ h, -K ≤ v h) (n : ℕ) (h : H) :
    trunc F n h ≤ v h + d^n*K := by
  induction n generalizing h with
  | zero => simp only [trunc, pow_zero, one_mul]; linarith [lo h]
  | succ n ih =>
    rw [trunc, pow_succ', mul_assoc]
    exact (hF _ _ _ ih h).trans (add_le_add (hv h) le_rfl)

lemma below (hF : Disc d F) (hu : ∀ h, u h ≤ F u h)
    {K : ℝ} (hi : ∀ h, u h ≤ K) (n : ℕ) (h : H) :
    u h ≤ trunc F n h + d^n*K := by
  induction n generalizing h with
  | zero => simpa [trunc] using hi h
  | succ n ih =>
    rw [trunc, pow_succ', mul_assoc]
    exact (hu h).trans (hF _ _ _ ih h)

lemma comparison (hd : 0 < d) (hd' : d < 1) (hF : Disc d F)
    (bu : Bdd u) (bv : Bdd v) (hu : ∀ h, u h ≤ F u h) (hv : ∀ h, F v h ≤ v h)
    (h : H) : u h ≤ v h := by
  obtain ⟨K,hK⟩ := bu
  obtain ⟨L,hL⟩ := bv
  by_contra! bad
  obtain ⟨n,hn⟩ := (small hd hd' (L+K) (sub_pos.mpr bad)).exists
  have h1 := below hF hu (fun i => (hK i).2) (n+1) h
  have h2 := above hF hv (fun i => (hL i).1) (n+1) h
  rw [pow_succ'] at h1 h2
  linarith

/-- A bounded recursive payoff is the limit of the actual finite returns. -/
theorem converges (hd : 0 < d) (hd' : d < 1) (hF : Disc d F)
    (bv : Bdd v) (fix : ∀ h, F v h = v h) (h : H) :
    Tendsto (fun n => trunc F n h) atTop (𝓝 (v h)) := by
  obtain ⟨K,hK⟩ := bv
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one hd.le hd').mul_const K
  have a : Tendsto (fun _ : ℕ => v h) atTop (𝓝 (v h)) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using a.sub z :
    Tendsto (fun n : ℕ => v h - d^n*K) atTop (𝓝 (v h)))
    (by simpa using a.add z : Tendsto (fun n : ℕ => v h + d^n*K) atTop (𝓝 (v h))) ?_ ?_
  · intro n
    exact sub_le_iff_le_add.mpr (below hF (fun i => (fix i).ge) (fun i => (hK i).2) n h)
  · exact fun n => above hF (fun i => (fix i).le) (fun i => (hK i).1) n h

/-- One-step inequalities are necessary and sufficient against entire deviations. -/
theorem deviation_iff {T : S → Op H} {s : S} (hd : 0 < d) (hd' : d < 1)
    (hT : ∀ t, Disc d (T t)) (bv : Bdd v) (fix : ∀ h, T s v h = v h) :
    NoGain T v ↔ ∀ t h, T t v h ≤ v h := by
  obtain ⟨K,hK⟩ := bv
  constructor
  · intro best t h
    by_contra! bad
    let e := (T t v h - v h)/2
    have he : 0 < e := by unfold e; linarith
    obtain ⟨n,hn,hsmall⟩ := ((best h t s e he).and (small hd hd' K he)).exists
    have low := below (hT s) (fun i => (fix i).ge) (fun i => (hK i).2) n
    have := hT t _ _ _ low h
    unfold e at hn hsmall
    linarith
  · intro best h t w e he
    filter_upwards [small hd hd' K he] with n hn
    have high := above (hT w) (best w) (fun i => (hK i).1) n
    exact (hT t _ _ _ high h).trans (add_le_add (best t h) hn.le)
end Discount

inductive Lot (A : Type) where
  | sure (x : A)
  | mix (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) (left right : Lot A)

namespace Lot
variable {A : Type}
def E : Lot A → (A → ℝ) → ℝ
  | sure x, f => f x
  | mix t _ _ l r, f => t*l.E f + (1-t)*r.E f

theorem shift (D : Lot A) (f g : A → ℝ) (k : ℝ) (h : ∀ x, f x ≤ g x + k) :
    D.E f ≤ D.E g + k := by
  induction D with
  | sure x => exact h x
  | mix t lo hi l r il ir =>
    simp only [E]
    linarith [mul_le_mul_of_nonneg_left il lo, mul_le_mul_of_nonneg_left ir (sub_nonneg.mpr hi)]

@[simp] theorem constE (D : Lot A) (k : ℝ) : D.E (fun _ => k) = k := by
  induction D with
  | sure => rfl
  | mix t lo hi l r il ir => simp only [E, il, ir]; ring

theorem upper (D : Lot A) {f : A → ℝ} {k : ℝ} (h : ∀ x, f x ≤ k) :
    D.E f ≤ k := by
  simpa using D.shift f (fun _ => k) 0 (by simpa using h)

theorem lower (D : Lot A) {f : A → ℝ} {k : ℝ} (h : ∀ x, k ≤ f x) :
    k ≤ D.E f := by
  simpa using D.shift (fun _ => k) f 0 (by simpa using h)

theorem affine (D : Lot A) (g : A → ℝ) (s t : ℝ) :
    D.E (fun x => s + t*g x) = s + t*D.E g := by
  induction D with
  | sure => rfl
  | mix w lo hi l r il ir => simp only [E, il, ir]; ring

theorem affUpper (D : Lot A) {f g : A → ℝ} {s t : ℝ}
    (h : ∀ x, f x ≤ s + t*g x) : D.E f ≤ s + t*D.E g := by
  rw [← affine]
  simpa using D.shift f (fun x => s + t*g x) 0 (by simpa using h)

theorem affLower (D : Lot A) {f g : A → ℝ} {s t : ℝ}
    (h : ∀ x, s + t*g x ≤ f x) : s + t*D.E g ≤ D.E f := by
  rw [← affine]
  simpa using D.shift (fun x => s + t*g x) f 0 (by simpa using h)
end Lot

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
abbrev Row (s : Menu) := Hist s → Lot Bool
abbrev Column (s : Menu) := Hist s → Lot (Col s)
abbrev Val (s : Menu) := Hist s → ℝ
def bit (x : Bool) : ℝ := if x then 1 else 0
def step (d : ℝ) (u : Bool → Col s → ℝ) (X : Row s) (Y : Column s) : Op (Hist s) :=
  fun v h => (Y h).E fun y => (X h).E fun x => u x y + d*v ((x,y)::h)

lemma disc_step {d : ℝ} (hd : 0 < d) (u : Bool → Col s → ℝ) (X : Row s) (Y : Column s) :
    Disc d (step d u X Y) := by
  intro f g r h i
  unfold step
  apply Lot.shift
  intro y
  apply Lot.shift
  intro x
  linarith [mul_le_mul_of_nonneg_left (h ((x,y)::i)) hd.le]

variable (g : Params)
def FI (Y : Column s) (X : Row s) := step g.a (fun x y => bit x - g.p*y.val) X Y
def FII (X : Row s) (Y : Column s) := step g.b (fun x y => 1 - bit x - g.c*y.val) X Y
lemma discI (Y : Column s) (X : Row s) : Disc g.a (FI g Y X) :=
  disc_step g.a0 _ X Y
lemma discII (X : Row s) (Y : Column s) : Disc g.b (FII g X Y) :=
  disc_step g.b0 _ X Y

def path (s : Menu) : ℕ → Hist s
  | 0 => []
  | n+1 => (false,L s)::path s n

/-- TL at every agreement history. Point masses encode the prescribed pure actions. -/
def OnPath (X : Row s) (Y : Column s) : Prop :=
  ∀ n, (∀ f, (X (path s n)).E f = f false) ∧ (∀ f, (Y (path s n)).E f = f (L s))

def Sustainable (s : Menu) : Prop :=
  ∃ (X : Row s) (Y : Column s) (v w : Val s),
    Optimal (FI g Y) X v ∧ Optimal (FII g X) Y w ∧
    OnPath X Y

def rent (d : ℝ) := 1/(1-d)
lemma rent_eq {d : ℝ} (hd : d < 1) : 1+d*rent d = rent d := by
  have ne := (sub_pos.mpr hd).ne'
  unfold rent
  field_simp
  ring

lemma bconst (c : ℝ) : Bdd (fun _ : H => c) :=
  ⟨|c|, fun _ => ⟨neg_abs_le c, le_abs_self c⟩⟩

lemma col_bounds {X : Row s} {Y : Column s} {w : Val s}
    (hw : Optimal (FII g X) Y w) (h : Hist s) : 0 ≤ w h ∧ w h ≤ rent g.b := by
  have best := (deviation_iff g.b0 g.b1 (discII g X) hw.bounded hw.recurs).mp hw.best
  constructor
  · refine comparison g.b0 g.b1 (discII g X (fun _ => .sure (L s))) (bconst 0)
      hw.bounded ?_ (best _) h
    intro i
    simp only [FII, step, Lot.E, L, mul_zero, sub_zero, add_zero]
    apply Lot.lower
    intro x
    cases x <;> simp [bit]
  · refine comparison g.b0 g.b1 (discII g X Y) hw.bounded (bconst (rent g.b))
      (fun i => (hw.recurs i).ge) ?_ h
    intro i
    unfold FII step
    apply Lot.upper
    intro y
    apply Lot.upper
    intro x
    have hp := mul_nonneg g.c0.le (s.unit _ y.property).1
    have hb : 0 ≤ bit x := by cases x <;> simp [bit]
    linarith [rent_eq g.b1]

lemma root_zero {X : Row s} {Y : Column s} {v : Val s}
    (hv : Optimal (FI g Y) X v)
    (pathOK : OnPath X Y) :
    v [] = 0 := by
  have hz : ∀ n k, trunc (FI g Y X) n (path s k) = 0 := by
    intro n
    induction n with
    | zero => intro k; rfl
    | succ n ih =>
      intro k
      simp only [trunc, FI, step, (pathOK k).1, (pathOK k).2]
      have H := ih (k+1)
      rw [path, FI] at H
      rw [H]
      simp [bit, L]
  have H := converges g.a0 g.a1 (discI g Y X) hv.bounded hv.recurs (path s 0)
  simp only [hz] at H
  exact tendsto_nhds_unique H tendsto_const_nhds

/-- When the expected value attains a pointwise ceiling, some maximizing
outcome has a second statistic at least as large as its mean. -/
lemma Lot.witness {A : Type} (D : Lot A) (f u : A → ℝ) (w : ℝ)
    (cap : ∀ y, f y ≤ w) (eq : D.E f = w) :
    ∃ y, f y = w ∧ D.E u ≤ u y := by
  induction D with
  | sure x => exact ⟨x,eq,le_rfl⟩
  | mix t lo hi l r il ir =>
    simp only [Lot.E] at eq ⊢
    by_cases t0 : t = 0
    · simp only [t0, zero_mul, sub_zero, one_mul, zero_add] at eq ⊢
      exact ir eq
    by_cases t1 : t = 1
    · simp only [t1, one_mul, sub_self, zero_mul, add_zero] at eq ⊢
      exact il eq
    have hl := l.upper cap
    have hr := r.upper cap
    have pl := mul_nonneg lo (sub_nonneg.mpr hl)
    have pr := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hr)
    have el : l.E f = w := by
      by_contra ne
      linarith [mul_pos (lt_of_le_of_ne lo (Ne.symm t0)) (sub_pos.mpr (lt_of_le_of_ne hl ne))]
    have er : r.E f = w := by
      by_contra ne
      linarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne hi t1)) (sub_pos.mpr (lt_of_le_of_ne hr ne))]
    obtain ⟨x,hx,ux⟩ := il el
    obtain ⟨y,hy,uy⟩ := ir er
    rcases le_total (u x) (u y) with h|h
    · exact ⟨y,hy,by linarith [mul_le_mul_of_nonneg_left (ux.trans h) lo,
          mul_le_mul_of_nonneg_left uy (sub_nonneg.mpr hi)]⟩
    · exact ⟨x,hx,by linarith [mul_le_mul_of_nonneg_left ux lo,
          mul_le_mul_of_nonneg_left (uy.trans h) (sub_nonneg.mpr hi)]⟩

lemma credible {X : Row s} {Y : Column s} {w : Val s}
    (hw : Optimal (FII g X) Y w) (h : Hist s) :
    ∃ y : Col s, g.c*y.val ≤ g.b*rent g.b ∧ (Y h).E (fun z => z.val) ≤ y.val := by
  let q := fun y : Col s => (X h).E fun x =>
    1 - bit x - g.c*y.val + g.b*w ((x,y)::h)
  have best : ∀ y, q y ≤ w h := fun y =>
    (deviation_iff g.b0 g.b1 (discII g X) hw.bounded hw.recurs).mp hw.best
      (fun _ => .sure y) h
  obtain ⟨y,hy,hm⟩ := (Y h).witness q (fun z => z.val) (w h) best (hw.recurs h)
  refine ⟨y,?_,hm⟩
  have hh : q y ≤ q (L s) + (g.b*rent g.b - g.c*y.val) := by
    apply Lot.shift
    intro x
    have h1 := mul_le_mul_of_nonneg_left (col_bounds g hw ((x,y)::h)).2 g.b0.le
    have h2 := mul_nonneg g.b0.le (col_bounds g hw ((x,L s)::h)).1
    rw [show (L s).val = 0 by rfl]
    linarith
  linarith [best (L s)]

/-- If no credible action deters, always playing B gives a strict improvement.
A strict inequality in just the first continuation round suffices. -/
lemma necessary (h : Sustainable g s) :
    ∃ y : Col s, 1 ≤ g.a*g.p*y.val ∧ g.c*y.val ≤ g.b*rent g.b := by
  obtain ⟨X,Y,v,w,hv,hw,hpath⟩ := h
  by_contra missing
  have cap : ∀ i, g.a*g.p*(Y i).E (fun y => y.val) < 1 := by
    intro i
    obtain ⟨y,hy,hm⟩ := credible g hw i
    have lt : g.a*g.p*y.val < 1 := lt_of_not_ge (fun hge => missing ⟨y,hge,hy⟩)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm (mul_pos g.a0 g.p0).le) lt
  let k := -(1/g.a)
  have hk : g.a*k = -1 := by
    unfold k
    rw [mul_neg, mul_one_div, div_self g.a0.ne']
  let B : Row s := fun _ => .sure true
  have best := (deviation_iff g.a0 g.a1 (discI g Y) hv.bounded hv.recurs).mp hv.best B
  have strict : ∀ i, k < FI g Y B (fun _ => k) i := by
    intro i
    apply lt_of_lt_of_le (b := (1+g.a*k) + (-g.p)*(Y i).E (fun y => y.val))
    · rw [hk, add_neg_cancel, zero_add]
      refine lt_of_mul_lt_mul_left ?_ g.a0.le
      linarith [cap i]
    · unfold FI step
      apply Lot.affLower
      intro y
      simp only [B, Lot.E, bit, ite_true]
      exact le_of_eq (by ring)
  have hold := comparison g.a0 g.a1 (discI g Y B) (bconst k) hv.bounded
    (fun i => (strict i).le) best
  have stiff : ∀ i, k < v i := by
    intro i
    have weak := discI g Y B (fun _ => k) v 0 (by simpa using hold) i
    rw [mul_zero, add_zero] at weak
    exact (strict i).trans_le (weak.trans (best i))
  have ho := best []
  simp only [FI, step, B, show ∀ f, (Y []).E f = f (L s) from (hpath 0).2,
    Lot.E, bit, ite_true, root_zero g hv hpath] at ho
  rw [show (L s).val = 0 by rfl] at ho
  linarith [mul_lt_mul_of_pos_left (stiff [(true,L s)]) g.a0]

inductive State where
  | agreement | response | exit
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

def playI (h : Hist s) := Lot.sure (row (state m h))
def playII (h : Hist s) := Lot.sure (col m (state m h))

def valueI : State → ℝ
  | agreement => 0
  | response => -(g.p*m.val)
  | exit => rent g.a

def valueII : State → ℝ
  | agreement => rent g.b
  | response => rent g.b - g.c*m.val
  | exit => 0

lemma bstates (f : State → ℝ) : Bdd (fun h => f (state m h)) := by
  let K := |f agreement| + |f response| + |f exit|
  refine ⟨K, fun h => abs_le.mp ?_⟩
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

/-- The strategy is explicit and uses only three public states. -/
lemma implement (hp : 1 ≤ g.a*g.p*m.val) (hc : g.c*m.val ≤ g.b*rent g.b) :
    Sustainable g s := by
  let X := playI m
  let Y := playII m
  let v : Val s := fun h => valueI g m (state m h)
  let w : Val s := fun h => valueII g m (state m h)
  have bv : Bdd v := bstates m _
  have bw : Bdd w := bstates m _
  have hv : ∀ h, FI g Y X v h = v h := fun h => obeyI g m (state m h)
  have hw : ∀ h, FII g X Y w h = w h := fun h => obeyII g m (state m h)
  refine ⟨X,Y,v,w,⟨bv,hv,?_⟩,⟨bw,hw,?_⟩,?_⟩
  · apply (deviation_iff g.a0 g.a1 (discI g Y) bv hv).mpr
    intro Z h
    exact (Z h).upper (f := fun x => bit x - g.p*(col m (state m h)).val +
      g.a*valueI g m (nextState m (state m h) x (col m (state m h))))
      (testI g m hp (state m h))
  · apply (deviation_iff g.b0 g.b1 (discII g X) bw hw).mpr
    intro Z h
    exact (Z h).upper (f := fun y => 1 - bit (row (state m h)) - g.c*y.val +
      g.b*valueII g m (nextState m (state m h) (row (state m h)) y))
      (testII g m hc (state m h))
  · intro n
    have ha : state m (path s n) = agreement := by
      induction n with
      | zero => rfl
      | succ n ih => simp [path, state, ih, nextState, col]
    simp [X,Y,playI,playII,ha,row,col,Lot.E]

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

#print axioms converges
#print axioms deviation_iff
#print axioms menu
#print axioms binary
#print axioms scaled
end Competition
