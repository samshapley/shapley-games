module
public import Shapley.Identification.Queries
public import Shapley.Identification.Moments
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
open Set
open scoped Classical
noncomputable section
namespace Identification.Adaptive

/-!
# Arbitrary real-valued second-moment queries

One can pick any partition into three blocks and any labeled block.
The next query and the stopping decision may depend on the entire
previous transcript of real numbers. Every such decision tree with
depth at most n admits a binary encoding of length n, once the two-block
data have been fixed.
-/

variable {P : Type} {v : Game P}

structure Request (P : Type) where
  blocks : Blocks P
  valid : Partition blocks
  size : blocks.length = 3
  block : Set P
  present : block ∈ blocks

def read (q : Request P) (w : Game P) :=
  average w q.blocks (fun x => (x q.block)^2)

lemma reorder (q : Request P) : ∃ A C, List.Perm [A,C,q.block] q.blocks := by
  obtain ⟨blocks,_,len,T,mem⟩ := q
  change ∃ A C, List.Perm [A,C,T] blocks
  rcases blocks with _|⟨A,_|⟨B,_|⟨C,_|⟨D,L⟩⟩⟩⟩ <;> simp at len
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with ha|hb|hc
  · subst A
    refine ⟨B,C,?_⟩
    have h : List.Perm [B,C,T] [B,T,C] := List.Perm.cons _ (List.Perm.swap ..)
    exact h.trans (List.Perm.swap ..)
  · subst B
    exact ⟨A,C,List.Perm.cons _ (List.Perm.swap ..)⟩
  · subst C
    exact ⟨A,B,List.Perm.refl _⟩

lemma standard (q : Request P) :
    ∃ A B : Set P, A ≠ ∅ ∧ B ≠ univ ∧ A ⊂ B ∧
      q.block = B \ A ∧ ([A,Bᶜ,B \ A] : Blocks P).Perm q.blocks := by
  obtain ⟨A,C,h⟩ := reorder q
  have part := q.valid.perm h
  have a : A ≠ ∅ := (part.nonempty A (by simp)).ne_empty
  have c : C ≠ ∅ := (part.nonempty C (by simp)).ne_empty
  have full : A ∪ (C ∪ q.block) = univ := by simpa using part.full
  have ac : Disjoint A C := (List.pairwise_cons.mp part.disj).1 _ (by simp)
  have ab : Disjoint A q.block := (List.pairwise_cons.mp part.disj).1 _ (by simp)
  have cb : Disjoint C q.block :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp part.disj).2).1 _ (by simp)
  have eq : q.block = Cᶜ \ A := by
    ext i
    constructor
    · intro b
      exact ⟨fun c => Set.disjoint_left.mp cb c b,fun a => Set.disjoint_left.mp ab a b⟩
    · intro k
      have m : i ∈ A ∨ i ∈ C ∨ i ∈ q.block := Set.eq_univ_iff_forall.mp full i
      exact (m.resolve_left k.2).resolve_left k.1
  have sub : A ⊂ Cᶜ := by
    refine ⟨fun i ha hc => Set.disjoint_left.mp ac ha hc,?_⟩
    intro incl
    have some : q.block.Nonempty := part.nonempty q.block (by simp)
    rw [eq] at some
    obtain ⟨x,hx⟩ := some
    exact hx.2 (incl hx.1)
  refine ⟨A,Cᶜ,a,by simpa using c,sub,eq,?_⟩
  rwa [compl_compl,←eq]

lemma reduced (q : Request P) :
    ∃ A B : Set P, A ≠ ∅ ∧ B ≠ univ ∧ A ⊂ B ∧
      ∀ u w, read q u = read q w ↔ moment u A B = moment w A B := by
  obtain ⟨A,B,a,b,sub,e,perm⟩ := standard q
  refine ⟨A,B,a,b,sub,?_⟩
  have f (u : Game P) : observe u q.blocks (fun x => (x q.block)^2) = moment u A B := by
    rw [e]
    exact (perm.symm.permutations'.map (fun r => (payout u r (B\A))^2)).sum_eq
  intro u w
  rw [read,read,average_iff,f,f]

/-- On fixed base data every such real answer is a function of one bit,
including when one of the two residuals is zero. -/
theorem binary (hv : v ∅ = 0) (q : Request P) :
    ∃ bit : Signs v → Bool, ∀ b c, bit b = bit c ↔ read q (signed b) = read q (signed c) := by
  obtain ⟨A,B,a,u,s,r⟩ := reduced q
  by_cases act : d v A ≠ 0 ∧ d v B ≠ 0
  · let t : Probe v := ⟨(⟨A,act.1⟩,⟨B,act.2⟩),s⟩
    refine ⟨fun b => Bits.answer (ends v) b t,?_⟩
    intro b c
    rw [r]
    exact (one_bit hv b c t).symm
  refine ⟨fun _ => false,?_⟩
  intro b c
  rw [r,probe_iff (same_signed b c hv) (base_change _ hv).1 (base_change _ hv).1 a u s]
  have z : d v A = 0 ∨ d v B = 0 := by tauto
  rcases z with e|e <;> simp [signed_d b hv,signed_d c hv,e]

inductive Tree (P : Type) : ℕ → Type
  | stop (n : ℕ) : Tree P n
  | ask {n : ℕ} (q : Request P) (next : ℝ → Tree P n) : Tree P (n+1)

def transcript {n : ℕ} (tree : Tree P n) (w : Game P) : List ℝ :=
  match tree with
  | .stop _ => []
  | .ask q next => read q w :: transcript (next (read q w)) w

lemma compress (hv : v ∅ = 0) {n : ℕ} (tree : Tree P n) :
    ∃ code : Signs v → Fin n → Bool, ∀ b c, code b = code c →
      transcript tree (signed b) = transcript tree (signed c) := by
  induction tree with
  | stop n => exact ⟨fun _ _ => false,fun _ _ _ => rfl⟩
  | @ask n q next ih =>
    obtain ⟨bit,hbit⟩ := binary hv q
    choose tail ok using ih
    refine ⟨fun b => Fin.cons (bit b) (tail (read q (signed b)) b),?_⟩
    intro b c e
    have head : bit b = bit c := by simpa using congrFun e 0
    have same := (hbit b c).mp head
    have rest : tail (read q (signed b)) b = tail (read q (signed c)) c := by
      funext i
      simpa using congrFun e i.succ
    rw [same] at rest
    rw [transcript,transcript,same,ok _ b c rest]

theorem lower [Fintype P] (hv : v ∅ = 0) {n : ℕ} (tree : Tree P n)
    (success : ∀ u w, Base v u → Base v w →
      transcript tree u = transcript tree w → SameLaw u w) :
    Nat.card (Split v) ≤ n + Nat.card (Component v) := by
  obtain ⟨code,h⟩ := compress hv tree
  exact (queries hv).2 n code fun b c e =>
    success _ _ (base_change b hv).2 (base_change c hv).2 (h b c e)

def request (hv : v ∅ = 0) (q : Probe v) : Request P where
  blocks := [q.val.1.val,q.val.2.valᶜ,q.val.2.val \ q.val.1.val]
  valid := probe_partition hv q
  size := rfl
  block := q.val.2.val \ q.val.1.val
  present := by simp

/-- Each member of the optimal fixed family is a legal moment query. -/
theorem upper [Fintype P] (hv : v ∅ = 0) :
    ∃ T : Finset (Probe v), T.card + Nat.card (Component v) = Nat.card (Split v) ∧
      ∀ u w, Base v u → Base v w →
        ((∀ q ∈ T, read (request hv q) u = read (request hv q) w) ↔ SameLaw u w) := by
  obtain ⟨T,size,good⟩ := (queries hv).1
  refine ⟨T,size,?_⟩
  intro u w hu hw
  obtain ⟨b,rfl,_⟩ := all_signs hu
  obtain ⟨c,rfl,_⟩ := all_signs hw
  simp only [read,average_iff]
  exact good b c

#print axioms binary
#print axioms lower
#print axioms upper
end Identification.Adaptive
