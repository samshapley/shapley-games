module
public import Mathlib.Data.List.Permutation
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Set
open scoped Classical
noncomputable section
namespace Identification

/-!
# Identification of a game from grouped marginal contributions

A partition is stored as a list of disjoint nonempty blocks covering
the players. We use all permutations with multiplicity one. We compare
sums rather than averages, as each comparison has the same sample size.
Players may be arbitrary. Only the number of observed blocks must be finite.
-/

variable {P : Type}
abbrev Game (P : Type) := Set P → ℝ
abbrev Blocks (P : Type) := List (Set P)

def cover (l : Blocks P) : Set P := {i | ∃ A ∈ l, i ∈ A}

@[simp] lemma cover_nil : cover ([] : Blocks P) = ∅ := by ext; simp [cover]
@[simp] lemma cover_cons (A : Set P) (l : Blocks P) :
    cover (A :: l) = A ∪ cover l := by ext; simp [cover,or_and_right,exists_or]
@[simp] lemma cover_append (l r : Blocks P) :
    cover (l ++ r) = cover l ∪ cover r := by ext; simp [cover,or_and_right,exists_or]
@[simp] lemma cover_reverse (l : Blocks P) : cover l.reverse = cover l := by ext; simp [cover]

structure Partition (l : Blocks P) : Prop where
  full : cover l = univ
  disj : l.Pairwise Disjoint
  nonempty : ∀ A ∈ l, A.Nonempty

lemma Partition.perm {l r : Blocks P} (h : Partition l) (p : r.Perm l) : Partition r := by
  constructor
  · exact (show cover r = cover l by ext; simp only [cover,mem_ofPred_eq,p.mem_iff]).trans h.full
  · exact p.symm.pairwise h.disj (fun d => d.symm)
  · exact fun A ha => h.nonempty A (p.mem_iff.mp ha)

lemma Partition.nodup {l : Blocks P} (h : Partition l) : l.Nodup := by
  apply h.disj.imp_of_mem
  intro A B ha _ d e
  subst B
  exact (h.nonempty A ha).ne_empty (disjoint_self.mp d)

def prior (B : Set P) : Blocks P → Set P
  | [] => ∅
  | A :: t => if B = A then ∅ else A ∪ prior B t

lemma prior_not_mem {B : Set P} {l : Blocks P} (h : B ∉ l) : prior B l = cover l := by
  induction l with
  | nil => simp [prior]
  | cons A t ih =>
    simp only [List.mem_cons,not_or] at h
    simp [prior,h.1,ih h.2]

lemma prior_append {B : Set P} {l : Blocks P} (h : B ∉ l) (r : Blocks P) :
    prior B (l ++ B :: r) = cover l := by
  induction l with
  | nil => simp [prior]
  | cons A t ih =>
    simp only [List.mem_cons,not_or] at h
    simp [prior,h.1,ih h.2]

/-- The vector indexed by block labels. Missing labels have zero payout. -/
def payout (v : Game P) (l : Blocks P) (B : Set P) :=
  v (prior B l ∪ B) - v (prior B l)

def dual (v : Game P) (S : Set P) := v univ - v Sᶜ

lemma absent {v : Game P} {l : Blocks P} (hl : Partition l) {B : Set P} (hb : B ∉ l) :
    payout v l B = 0 := by simp [payout,prior_not_mem hb,hl.full]

lemma split_disjoint {l r : Blocks P} (hl : (l++r).Pairwise Disjoint) :
    Disjoint (cover l) (cover r) := by
  apply Set.disjoint_left.mpr
  rintro i ⟨A,hA,hi⟩ ⟨B,hB,hj⟩
  exact Set.disjoint_left.mp ((List.pairwise_append.mp hl).2.2 A hA B hB) hi hj

lemma partition_compl {l r : Blocks P} (h : Partition (l++r)) :
    (cover l)ᶜ = cover r := by
  have full := h.full
  rw [cover_append] at full
  have d := Set.disjoint_left.mp (split_disjoint h.disj)
  ext i
  have u := Set.eq_univ_iff_forall.mp full i
  exact ⟨fun hi => Or.resolve_left u hi,fun hi hj => d hj hi⟩

lemma reversed (v : Game P) {l : Blocks P} (hl : Partition l) :
    payout v l.reverse = payout (dual v) l := by
  funext B
  by_cases hb : B ∈ l
  · obtain ⟨a,b,rfl⟩ := List.append_of_mem hb
    have nd := List.nodup_append.mp hl.nodup
    have ha : B ∉ a := fun hh => nd.2.2 B hh B (by simp) rfl
    have hr : B ∉ b.reverse := by simpa using (List.nodup_cons.mp nd.2.1).1
    have c1 := partition_compl hl
    rw [cover_cons] at c1
    have c2 := partition_compl (l:=a++[B]) (r:=b) (by simpa using hl)
    simp only [cover_append,cover_cons,cover_nil,union_empty] at c2
    simp only [payout,dual,List.reverse_append,List.reverse_cons,List.append_assoc,
      List.cons_append,List.nil_append,prior_append ha,prior_append hr,cover_reverse,c1,c2,
      union_comm (cover b) B]
    ring
  · rw [absent hl hb, absent (hl.perm (List.reverse_perm l)) (by simpa using hb)]

def cut (l : Blocks P) (S : Set P) : Prop := ∃ a, List.IsPrefix a l ∧ cover a = S

lemma comparable {l : Blocks P} {S T : Set P} (hs : cut l S) (ht : cut l T) :
    S ⊆ T ∨ T ⊆ S := by
  rcases hs with ⟨a,ha,rfl⟩
  rcases ht with ⟨b,hb,rfl⟩
  have mono {a b : Blocks P} (h : List.IsPrefix a b) : cover a ⊆ cover b := by
    obtain ⟨r,rfl⟩ := h
    rw [cover_append]
    exact subset_union_left
  exact (List.prefix_or_prefix_of_prefix ha hb).imp mono mono

lemma match_cuts {v w : Game P} {l : Blocks P} (hl : Partition l)
    (h : ∀ S, cut l S → v S = w S) : payout v l = payout w l := by
  funext B
  by_cases hb : B ∈ l
  · obtain ⟨a,b,rfl⟩ := List.append_of_mem hb
    have nd := List.nodup_append.mp hl.nodup
    have ha : B ∉ a := fun hh => nd.2.2 B hh B (by simp) rfl
    have c1 : cut (a ++ B::b) (cover a) := ⟨a,List.prefix_append _ _,rfl⟩
    have c2 : cut (a ++ B::b) (cover a ∪ B) := ⟨a++[B],⟨b,by simp⟩,by simp⟩
    simp only [payout, prior_append ha,h _ c1,h _ c2]
  · rw [absent hl hb,absent hl hb]


/-- Twice the residual from the self-dual part. -/
def d (v : Game P) (S : Set P) := v S + v Sᶜ - v univ

/-- The diagonal gives the squares, nested pairs give the edge products.
Complementing either side leaves d unchanged. -/
structure DataAgree (v w : Game P) : Prop where
  total : v univ = w univ
  diff : ∀ S, v S - v Sᶜ = w S - w Sᶜ
  prod : ∀ A B, A ⊆ B → d v A * d v B = d w A * d w B

lemma alternatives {v w : Game P} (h : DataAgree v w) (l : Blocks P) :
    (∀ S, cut l S → w S = v S) ∨ (∀ S, cut l S → w S = dual v S) := by
  by_cases h₀ : ∀ S, cut l S → w S = v S
  · exact Or.inl h₀
  right
  push Not at h₀
  obtain ⟨A,hA,hne⟩ := h₀
  have inv : d v A ≠ d w A := by
    unfold d
    intro e
    apply hne
    linarith [h.total,h.diff A]
  have flip : d w A = -d v A := by
    have eq := h.prod A A (by rfl)
    have z : (d v A - d w A)*(d w A + d v A) = 0 := by linarith
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr inv))
  have nz : d v A ≠ 0 := by intro z; apply inv; rw [flip,z,neg_zero]
  intro B hB
  have same : d v A * d v B = d w A * d w B := by
    rcases comparable hA hB with e|e
    · exact h.prod A B e
    · rw [mul_comm,mul_comm (d w A)]
      exact h.prod B A e
  rw [flip,neg_mul,←mul_neg] at same
  have ne := mul_left_cancel₀ nz same
  unfold d at ne
  unfold dual
  linarith [h.diff B,h.total]

lemma pair {v w : Game P} (h : DataAgree v w) {l : Blocks P} (hl : Partition l)
    (F : Game P → ℝ) :
    F (payout v l) + F (payout v l.reverse) =
      F (payout w l) + F (payout w l.reverse) := by
  rw [reversed v hl, reversed w hl]
  rcases alternatives h l with same|flip
  · have e : ∀ S, cut l S → dual w S = dual v S := by
      intro S hS
      unfold dual
      linarith [same S hS,h.total,h.diff S]
    rw [match_cuts hl same,match_cuts hl e]
  · have e : ∀ S, cut l S → dual w S = v S := by
      intro S hS
      have eq := flip S hS
      unfold dual at *
      linarith [eq,h.total,h.diff S]
    rw [match_cuts hl flip,match_cuts hl e,add_comm]

/-- All bounded or unbounded tests are permitted on this finite sample. -/
def observe (v : Game P) (l : Blocks P) (F : Game P → ℝ) : ℝ :=
  (l.permutations'.map (fun a => F (payout v a))).sum

def SameLaw (v w : Game P) : Prop :=
  ∀ l, Partition l → ∀ F, observe v l F = observe w l F

lemma reverse_orders {l : Blocks P} (hl : Partition l) :
    (l.permutations'.map List.reverse).Perm l.permutations' := by
  have nd := (List.permutations_perm_permutations' l).nodup (List.nodup_permutations l hl.nodup)
  rw [List.perm_ext_iff_of_nodup (nd.map List.reverse_injective) nd]
  intro a
  constructor
  · intro ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact List.mem_permutations'.mpr ((List.reverse_perm b).trans (List.mem_permutations'.mp hb))
  · intro ha
    exact List.mem_map.mpr ⟨a.reverse,List.mem_permutations'.mpr
      ((List.reverse_perm a).trans (List.mem_permutations'.mp ha)),by simp⟩

lemma double_obs (v : Game P) {l : Blocks P} (hl : Partition l) (F : Game P → ℝ) :
    (l.permutations'.map (fun a => F (payout v a) + F (payout v a.reverse))).sum =
      observe v l F + observe v l F := by
  rw [List.sum_map_add]
  have e := ((reverse_orders hl).map (fun a => F (payout v a))).sum_eq
  simp only [List.map_map,Function.comp_def] at e
  simp only [observe,e]

theorem DataAgree.sufficient {v w : Game P} (h : DataAgree v w) : SameLaw v w := by
  intro l hl F
  have hh : l.permutations'.map (fun a => F (payout v a) + F (payout v a.reverse)) =
      l.permutations'.map (fun a => F (payout w a) + F (payout w a.reverse)) := by
    apply List.map_congr_left
    intro a ha
    exact pair h (hl.perm (List.mem_permutations'.mp ha)) F
  have e := congrArg List.sum hh
  rw [double_obs v hl F,double_obs w hl F] at e
  linarith


/-- Same first and second raw moments for each of at most three blocks. -/
def SameMoments (v w : Game P) : Prop :=
  ∀ l, Partition l → l.length ≤ 3 → ∀ B ∈ l,
    observe v l (fun x => x B) = observe w l (fun x => x B) ∧
    observe v l (fun x => (x B)^2) = observe w l (fun x => (x B)^2)

lemma SameLaw.moments {v w : Game P} (h : SameLaw v w) : SameMoments v w :=
  fun l hl _ B _ => ⟨h l hl (fun x => x B), h l hl (fun x => (x B)^2)⟩

lemma one [Nonempty P] : Partition ([univ] : Blocks P) := by
  constructor <;> simp

lemma two {S : Set P} (h0 : S ≠ ∅) (h1 : S ≠ univ) : Partition [S,Sᶜ] := by
  constructor
  · simp
  · simp [Set.disjoint_left]
  · simp [Set.nonempty_iff_ne_empty,h0,h1]

lemma three {A B : Set P} (h0 : A ≠ ∅) (h1 : B ≠ univ) (h : A ⊂ B) :
    Partition [A,Bᶜ,B\A] := by
  constructor
  · ext i
    simp
    tauto
  · simp
    exact ⟨⟨Set.disjoint_left.mpr fun _ x y => y (h.1 x),
      Set.disjoint_left.mpr fun _ x y => y.2 x⟩,Set.disjoint_left.mpr fun _ x y => x y.1⟩
  · simp [Set.nonempty_iff_ne_empty,h0,h1,Set.sdiff_eq_empty,h.2]

lemma get_total [Nonempty P] {v w : Game P} (hv : v ∅ = 0) (hw : w ∅ = 0)
    (h : SameMoments v w) : v univ = w univ := by
  have e := (h _ one (by simp) univ (by simp)).1
  simpa [observe,payout,prior,List.permutations',List.permutations'Aux,hv,hw] using e

lemma split_moments {v w : Game P} (hv : v ∅ = 0) (hw : w ∅ = 0)
    (h : SameMoments v w) (hV : v univ = w univ) (S : Set P) :
    v S - v Sᶜ = w S - w Sᶜ ∧
      v S ^ 2 + (v univ - v Sᶜ)^2 = w S ^ 2 + (w univ - w Sᶜ)^2 := by
  by_cases h0 : S = ∅
  · simp [h0,hv,hw,hV]
  by_cases h1 : S = univ
  · simp [h1,hv,hw,hV]
  have e := h _ (two h0 h1) (by simp) S (by simp)
  have ne : S ≠ Sᶜ := by
    intro eq
    apply h0
    exact disjoint_self.mp (show Disjoint S S by nth_rw 2 [eq]; exact Set.disjoint_left.mpr (fun _ x y => y x))
  simp [observe,payout,prior,List.permutations',List.permutations'Aux,ne,hv,hw] at e
  exact ⟨by linarith [e.1],e.2⟩


lemma third (v : Game P) (hv : v ∅ = 0) {A B : Set P}
    (h0 : A ≠ ∅) (h1 : B ≠ univ) (h : A ⊂ B) :
    observe v [A,Bᶜ,B\A] (fun x => (x (B\A))^2) =
    2*(v (B\A)^2 + (v univ - v (B\A)ᶜ)^2) +
    (v B - v A)^2 + (v Aᶜ - v Bᶜ)^2 := by
  have nd := (three h0 h1 h).nodup
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have hA := Ne.symm nd.1.2
  have hB := Ne.symm nd.2.1
  have l : A ∪ (B\A) = B := by ext i; have e : i ∈ A → i ∈ B := fun a => h.1 a; simp; tauto
  have r : Bᶜ ∪ (B\A) = Aᶜ := by ext i; have e : i ∈ A → i ∈ B := fun a => h.1 a; simp; tauto
  have u : A ∪ Bᶜ = (B\A)ᶜ := by ext; simp; tauto
  have u' : Bᶜ ∪ A = (B\A)ᶜ := (union_comm _ _).trans u
  simp [observe,List.permutations',List.permutations'Aux,payout,prior,hA,hB,hv,l,r,u,u']
  ring

lemma get_prod {v w : Game P} (hv : v ∅ = 0) (hw : w ∅ = 0)
    (h : SameMoments v w) (hV : v univ = w univ) (A B : Set P) (hab : A ⊆ B) :
    d v A * d v B = d w A * d w B := by
  have both := split_moments hv hw h hV
  have sq (S : Set P) : d v S * d v S = d w S * d w S := by
    have eq := congrArg (fun t : ℝ => (t + v univ)^2) (both S).1
    have e := (both S).2
    unfold d
    rw [hV] at eq e ⊢
    linarith
  by_cases h0 : A = ∅
  · simp [d,h0,hv,hw]
  by_cases h1 : B = univ
  · simp [d,h1,hv,hw]
  by_cases he : A = B
  · rw [he]; exact sq B
  have ss : A ⊂ B := ⟨hab,fun e => he (Set.Subset.antisymm hab e)⟩
  have e := (h _ (three h0 h1 ss) (by simp) (B\A) (by simp)).2
  rw [third v hv h0 h1 ss,third w hw h0 h1 ss,(both (B\A)).2] at e
  have f := congrArg (fun t : ℝ => t^2) (congrArg₂ (·-·) (both A).1 (both B).1)
  have a := sq A
  have b := sq B
  unfold d at a b ⊢
  rw [hV] at a b ⊢
  linarith

theorem SameMoments.necessary [Nonempty P] {v w : Game P}
    (h : SameMoments v w) (hv : v ∅ = 0) (hw : w ∅ = 0) : DataAgree v w := by
  have hV := get_total hv hw h
  exact ⟨hV,fun S => (split_moments hv hw h hV S).1,get_prod hv hw h hV⟩

/-- The main identification theorem. -/
theorem identification [Nonempty P] {v w : Game P} (hv : v ∅ = 0) (hw : w ∅ = 0) :
    SameLaw v w ↔ SameMoments v w :=
  ⟨SameLaw.moments,fun h => (h.necessary hv hw).sufficient⟩

theorem classification [Nonempty P] {v w : Game P} (hv : v ∅ = 0) (hw : w ∅ = 0) :
    SameLaw v w ↔ DataAgree v w :=
  ⟨fun h => h.moments.necessary hv hw,DataAgree.sufficient⟩

#print axioms identification
#print axioms classification
end Identification
