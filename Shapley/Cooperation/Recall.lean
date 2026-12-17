module
public import Shapley.Cooperation.Lotteries

@[expose] public section
noncomputable section
open Filter Topology
namespace Competition.Recall

/-!
# Stationary strategies with one period of recall

Only the equilibrium strategies are restricted. Deviations can depend on the
entire public history. Every distribution on a binary move is a single coin.
At every history both players observe the last realized pair and the two
coins are independent. Start with TL and prescribe TL again after TL.
-/

abbrev Cell := Bool × Bool
abbrev TL : Cell := (false,false)
abbrev TR : Cell := (false,true)
abbrev BL : Cell := (true,false)
abbrev BR : Cell := (true,true)
abbrev Chance := Set.Icc (0 : ℝ) 1
abbrev Policy := Cell → Chance
abbrev Values := Cell → ℝ

def right : Col two := ⟨1,Or.inr rfl⟩

def last : Hist two → Cell
  | [] => TL
  | (x,y)::_ => (x, if y.val = 0 then false else true)

def representative (s : Cell) : Hist two := [(s.1, if s.2 then right else L two)]

@[simp] lemma rep (s : Cell) : last (representative s) = s := by
  obtain ⟨x,y⟩ := s
  cases y <;> simp [representative,last,right,L]

def toss {A : Type} (p : Chance) (lo hi : A) : Lot A :=
  .mix p.val p.property.1 p.property.2 (.sure hi) (.sure lo)

def rows (X : Policy) : Row two := fun h => toss (X (last h)) false true
def cols (Y : Policy) : Column two := fun h => toss (Y (last h)) (L two) right

structure Start (X Y : Policy) : Prop where
  x : (X TL).val = 0
  y : (Y TL).val = 0

def Pure (X : Policy) : Prop := ∀ s, (X s).val = 0 ∨ (X s).val = 1

variable (g : Params)

def Works (X Y : Policy) : Prop :=
  ∃ v w : Val two, Optimal (FI g (cols Y)) (rows X) v ∧
    Optimal (FII g (rows X)) (cols Y) w

def Memory : Prop := ∃ X Y, Start X Y ∧ Works g X Y
def PureMemory : Prop := ∃ X Y, Start X Y ∧ Pure X ∧ Pure Y ∧ Works g X Y

lemma agree {X Y : Policy} (h : Start X Y) : OnPath (rows X) (cols Y) := by
  intro n
  have e : last (path two n) = TL := by cases n <;> simp [last,path,TL,L]
  simp [rows,cols,e,h.x,h.y,toss,Lot.E]

lemma unrestricted (h : Memory g) : 1 ≤ g.a*g.p ∧ g.c ≤ g.b/(1-g.b) := by
  obtain ⟨X,Y,s,v,w,hv,hw⟩ := h
  exact (binary g).mp ⟨_,_,v,w,hv,hw,agree s⟩

def lift (v : Values) : Val two := fun h => v (last h)

lemma bdd_lift (v : Values) : Bdd (lift v) := by
  refine ⟨|v TL| + |v TR| + |v BL| + |v BR|,fun h => ?_⟩
  have hh : |lift v h| ≤ |v TL| + |v TR| + |v BL| + |v BR| := by
    unfold lift
    rcases last h with ⟨x,y⟩
    cases x <;> cases y <;>
      simp only [TL,TR,BL,BR] <;>
      linarith [abs_nonneg (v (false,false)), abs_nonneg (v (false,true)),
        abs_nonneg (v (true,false)), abs_nonneg (v (true,true))]
  exact abs_le.mp hh

/-- A recursive value for a rule with one period of recall depends on the
last pair. Prove this first for all truncations, then take their limits. -/
lemma factors (X Y : Policy) {d : ℝ} (hd : 0 < d) (hd' : d < 1)
    (u : Bool → Col two → ℝ) (v : Val two) (bv : Bdd v)
    (eq : ∀ h, step d u (rows X) (cols Y) v h = v h) :
    ∃ V, v = lift V := by
  let F := step d u (rows X) (cols Y)
  have aux (n : ℕ) (h k : Hist two) (e : last h = last k) :
      trunc F n h = trunc F n k := by
    induction n generalizing h k with
    | zero => rfl
    | succ n ih =>
      have next (x : Bool) (y : Col two) :
          trunc F n ((x,y)::h) = trunc F n ((x,y)::k) := ih _ _ rfl
      rw [trunc]
      change step d u (rows X) (cols Y) (trunc F n) h =
        step d u (rows X) (cols Y) (trunc F n) k
      simp only [step,rows,cols,e,next]
  refine ⟨fun s => v (representative s),?_⟩
  funext h
  have limit := converges hd hd' (disc_step hd u (rows X) (cols Y)) bv eq
  have e : (fun n => trunc F n h) =
      (fun n => trunc F n (representative (last h))) :=
    funext fun n => aux n _ _ (rep _).symm
  have a : Tendsto (fun n => trunc F n h) atTop (𝓝 (v h)) := limit h
  rw [e] at a
  exact tendsto_nhds_unique a (limit _)

def mix (p lo hi : ℝ) := p * hi + (1-p) * lo
@[simp] lemma mix_zero (a b : ℝ) : mix 0 a b = a := by simp [mix]
@[simp] lemma mix_one (a b : ℝ) : mix 1 a b = b := by simp [mix]

structure BestCoin (p a b z : ℝ) : Prop where
  low : a ≤ z
  high : b ≤ z
  value : mix p a b = z

lemma BestCoin.used {p a b z : ℝ} (h : BestCoin p a b z) (hp : 0 < p) (hp' : p ≤ 1) :
    z = b := by
  by_contra ne
  have lt : b < z := lt_of_le_of_ne h.high (Ne.symm ne)
  have e := h.value
  unfold mix at e
  linarith [mul_lt_mul_of_pos_left lt hp,
    mul_le_mul_of_nonneg_left h.low (sub_nonneg.mpr hp')]

lemma BestCoin.unused {a b z : ℝ} (h : BestCoin 0 a b z) : z = a := by
  simpa using h.value.symm

def rowT (u : Values) (r : ℝ) := mix r (g.a*u TL) (-g.p+g.a*u TR)
def rowB (u : Values) (r : ℝ) := mix r (1+g.a*u BL) (1-g.p+g.a*u BR)
def colL (w : Values) (q : ℝ) := mix q (1+g.b*w TL) (g.b*w BL)
def colR (w : Values) (q : ℝ) := mix q (1-g.c+g.b*w TR) (-g.c+g.b*w BR)

def Local (X Y : Policy) (u w : Values) : Prop :=
  ∀ s, BestCoin (X s).val (rowT g u (Y s).val) (rowB g u (Y s).val) (u s) ∧
       BestCoin (Y s).val (colL g w (X s).val) (colR g w (X s).val) (w s)

lemma row_calc (Y : Policy) (x : Row two) (u : Values) (h : Hist two) :
    FI g (cols Y) x (lift u) h = (x h).E (fun i =>
      if i then rowB g u (Y (last h)).val else rowT g u (Y (last h)).val) := by
  unfold FI step
  generalize x h = d
  induction d with
  | sure i => cases i <;>
      simp [cols,toss,Lot.E,lift,bit,L,right,last,rowB,rowT,TL,TR,BL,BR,mix]
  | mix t lo hi l r il ir =>
    simp only [cols,toss,Lot.E] at il ir ⊢
    rw [← il,← ir]
    ring

lemma col_calc (X : Policy) (y : Column two) (w : Values) (h : Hist two) :
    FII g (rows X) y (lift w) h = (y h).E (fun j =>
      if j.val = 0 then colL g w (X (last h)).val else colR g w (X (last h)).val) := by
  unfold FII step
  generalize y h = d
  induction d with
  | sure j =>
    have e : j.val = 0 ∨ j.val = 1 := j.property
    rcases e with e|e <;>
      simp [rows,toss,Lot.E,lift,bit,last,e,colL,colR,TL,TR,BL,BR,mix]
  | mix t lo hi l r il ir => simp only [Lot.E,il,ir]

lemma recI (X Y : Policy) (u : Values) (h : Hist two) :
    FI g (cols Y) (rows X) (lift u) h = mix (X (last h)).val
      (rowT g u (Y (last h)).val) (rowB g u (Y (last h)).val) := by
  rw [row_calc]
  rfl

lemma recII (X Y : Policy) (w : Values) (h : Hist two) :
    FII g (rows X) (cols Y) (lift w) h = mix (Y (last h)).val
      (colL g w (X (last h)).val) (colR g w (X (last h)).val) := by
  rw [col_calc]
  simp [cols,toss,Lot.E,L,right,mix]

lemma necessary_local {X Y : Policy} (h : Works g X Y) :
    ∃ u w, Local g X Y u w ∧ ∀ s, 0 ≤ w s ∧ w s ≤ rent g.b := by
  obtain ⟨v,z,hv,hz⟩ := h
  obtain ⟨u,rfl⟩ := factors X Y g.a0 g.a1 (fun i j => bit i - g.p*j.val) v
    hv.bounded hv.recurs
  obtain ⟨w,rfl⟩ := factors X Y g.b0 g.b1 (fun i j => 1 - bit i - g.c*j.val) z
    hz.bounded hz.recurs
  refine ⟨u,w,?_,fun s => ?_⟩
  · intro s
    have a := (deviation_iff g.a0 g.a1 (discI g (cols Y)) hv.bounded hv.recurs).mp hv.best
    have b := (deviation_iff g.b0 g.b1 (discII g (rows X)) hz.bounded hz.recurs).mp hz.best
    constructor
    · constructor
      · simpa [row_calc,Lot.E,lift] using a (fun _ => .sure false) (representative s)
      · simpa [row_calc,Lot.E,lift] using a (fun _ => .sure true) (representative s)
      · simpa only [recI,lift,rep] using hv.recurs (representative s)
    · constructor
      · simpa [col_calc,Lot.E,L,lift] using b (fun _ => .sure (L two)) (representative s)
      · simpa [col_calc,Lot.E,right,lift] using b (fun _ => .sure right) (representative s)
      · simpa only [recII,lift,rep] using hz.recurs (representative s)
  · simpa only [lift,rep] using col_bounds g hz (representative s)

lemma sufficient_local {X Y : Policy} {u w : Values} (h : Local g X Y u w) :
    Works g X Y := by
  have a (k : Hist two) : FI g (cols Y) (rows X) (lift u) k = lift u k := by
    rw [recI]
    exact (h (last k)).1.value
  have b (k : Hist two) : FII g (rows X) (cols Y) (lift w) k = lift w k := by
    rw [recII]
    exact (h (last k)).2.value
  refine ⟨_,_,⟨bdd_lift u,a,?_⟩,⟨bdd_lift w,b,?_⟩⟩
  · apply (deviation_iff g.a0 g.a1 (discI g (cols Y)) (bdd_lift u) a).mpr
    intro x k
    rw [row_calc]
    apply Lot.upper
    intro i
    cases i
    · exact (h (last k)).1.low
    · exact (h (last k)).1.high
  · apply (deviation_iff g.b0 g.b1 (discII g (rows X)) (bdd_lift w) b).mpr
    intro y k
    rw [col_calc]
    apply Lot.upper
    intro j
    split
    · exact (h (last k)).2.low
    · exact (h (last k)).2.high

/-- The admissible lotteries at every last pair are exactly the Nash pairs
of the same two-by-two continuation game. -/
theorem reduction (X Y : Policy) : Works g X Y ↔ ∃ u w, Local g X Y u w := by
  constructor
  · intro ok
    obtain ⟨u,w,z,_⟩ := necessary_local g ok
    exact ⟨u,w,z⟩
  · rintro ⟨u,w,h⟩
    exact sufficient_local g h

#print axioms reduction
end Competition.Recall
