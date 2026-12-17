module
public import Shapley.Identification.Components
public import Shapley.Identification.Bits

@[expose] public section
open Set
open scoped Classical
noncomputable section
namespace Identification
variable {P : Type} {v w : Game P}

/-!
# The exact number of further questions

Fix the two-block data. There is one free sign for each active split.
A probe is a proper inclusion of active sides A ⊂ B. Its observation
is the second raw moment of B \\ A in the partition [A, Bᶜ, B \\ A],
multiplied by six. Bits.optimal counts how many such observations suffice.
-/

def opposite (v : Game P) (A B : Vertex v) := A.val = B.valᶜ
abbrev Split (v : Game P) := Quot (opposite v)
abbrev Signs (v : Game P) := Split v → Bool
abbrev Probe (v : Game P) := {e : Vertex v × Vertex v // e.1.val ⊂ e.2.val}
def ends (v : Game P) (q : Probe v) : Split v × Split v :=
  (Quot.mk _ q.val.1,Quot.mk _ q.val.2)

lemma finite_splits (v : Game P) [Finite P] : Finite (Split v) :=
  Finite.of_surjective (Quot.mk (opposite v)) Quot.exists_rep

def bitAt (b : Signs v) (A : Set P) : Bool :=
  if h : d v A ≠ 0 then b (Quot.mk _ ⟨A,h⟩) else false

def signed (b : Signs v) : Game P := fun A => if bitAt b A then dual v A else v A

lemma on_vertex (b : Signs v) (A : Vertex v) : bitAt b A.val = b (Quot.mk _ A) := by
  simp [bitAt,A.property]

lemma on_opposite (b : Signs v) (A : Set P) : bitAt b Aᶜ = bitAt b A := by
  by_cases h : d v A = 0
  · simp [bitAt,h,dc]
  let X : Vertex v := ⟨A,h⟩
  let Y : Vertex v := ⟨Aᶜ,by rw [dc]; exact h⟩
  have e : Quot.mk (opposite v) Y = Quot.mk _ X := Quot.sound rfl
  exact (on_vertex b Y).trans ((congrArg b e).trans (on_vertex b X).symm)

lemma signed_d (b : Signs v) (hv : v ∅ = 0) (A : Set P) :
    d (signed b) A = if bitAt b A then -d v A else d v A := by
  simp only [d,signed,on_opposite,dual,compl_compl,compl_univ,hv,sub_zero,ite_self]
  cases bitAt b A <;> simp
  ring

/-- Grand total, complementary differences and magnitudes recovered by
the one- and two-block experiments. -/
structure Base (v w : Game P) : Prop where
  total : v univ = w univ
  diff : ∀ A, v A - v Aᶜ = w A - w Aᶜ
  sq : ∀ A, (d v A)^2 = (d w A)^2

lemma base_change (b : Signs v) (hv : v ∅ = 0) :
    signed b ∅ = 0 ∧ Base v (signed b) := by
  refine ⟨by simp [signed,dual,hv],by simp [signed,dual,hv],?_,?_⟩
  · intro A
    simp only [signed,dual,on_opposite,compl_compl]
    cases bitAt b A <;> simp
  · intro A
    rw [signed_d b hv]
    split <;> simp

lemma same_signed (b c : Signs v) (hv : v ∅ = 0) : Base (signed b) (signed c) := by
  have h := (base_change b hv).2
  have g := (base_change c hv).2
  exact ⟨h.total.symm.trans g.total,fun A => (h.diff A).symm.trans (g.diff A),
    fun A => (h.sq A).symm.trans (g.sq A)⟩

lemma all_signs (h : Base v w) : ∃! b : Signs v, signed b = w := by
  have eq (A : Set P) : v A = w A ↔ d v A = d w A := by
    unfold d
    constructor <;> intro e <;> linarith [h.diff A,h.total]
  let b : Signs v := Quot.lift (fun A : Vertex v => decide (v A.val ≠ w A.val)) (by
    intro A B e
    change A.val = B.valᶜ at e
    simp only [ne_eq,eq,e,dc])
  have atv (A : Vertex v) : bitAt b A.val = decide (v A.val ≠ w A.val) := on_vertex b A
  have realize : signed b = w := by
    funext A
    by_cases ha : d v A = 0
    · have he : v A = w A := by
        apply (eq A).mpr
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.sq A) with e|e <;> linarith
      simp only [signed,bitAt,ha,ne_eq,not_true_eq_false,dite_false,Bool.false_eq_true,ite_false,he]
    rw [signed,show bitAt b A = _ from atv ⟨A,ha⟩]
    simp only [decide_eq_true_eq]
    split
    · rename_i ne
      have neg := (sq_eq_sq_iff_eq_or_eq_neg.mp (h.sq A)).resolve_left (mt (eq A).mpr ne)
      unfold d at neg
      unfold dual
      linarith [h.total,h.diff A]
    · exact not_not.mp (by assumption)
  refine ⟨b,realize,?_⟩
  intro c hc
  funext q
  induction q using Quot.inductionOn with
  | _ A =>
    have ne : dual v A.val ≠ v A.val := by
      intro h'
      apply A.property
      unfold dual at h'
      unfold d
      linarith
    have e := congrFun (hc.trans realize.symm) A.val
    simp only [signed,on_vertex] at e
    cases x : c (Quot.mk _ A) <;> cases y : b (Quot.mk _ A) <;>
      simp [x,y,ne,Ne.symm ne] at e ⊢

def moment (w : Game P) (A B : Set P) :=
  observe w [A,Bᶜ,B\A] (fun x => (x (B\A))^2)

lemma moment_eq (v : Game P) (hv : v ∅ = 0) {A B : Set P} (h0 : A ≠ ∅)
    (h1 : B ≠ univ) (sub : A ⊂ B) :
    2 * moment v A B =
      2 * ((d v (B\A))^2 + (v (B\A) - v (B\A)ᶜ + v univ)^2) +
      (d v B)^2 + (d v A)^2 - 2 * (d v A * d v B) +
      ((v B - v Bᶜ) - (v A - v Aᶜ))^2 := by
  rw [moment,third v hv h0 h1 sub]
  unfold d
  ring

lemma probe_iff (h : Base v w) (hv : v ∅ = 0) (hw : w ∅ = 0) {A B : Set P}
    (h0 : A ≠ ∅) (h1 : B ≠ univ) (sub : A ⊂ B) :
    moment v A B = moment w A B ↔ d v A * d v B = d w A * d w B := by
  have e := moment_eq v hv h0 h1 sub
  rw [h.sq _,h.diff _,h.total,h.sq B,h.sq A,h.diff B,h.diff A] at e
  have f := moment_eq w hw h0 h1 sub
  constructor <;> intro t <;> linarith only [e,f,t]

def result (b : Signs v) (q : Probe v) :=
  moment (signed b) q.val.1.val q.val.2.val

lemma product_bit (b : Signs v) (q : Probe v) (hv : v ∅ = 0) :
    d (signed b) q.val.1.val * d (signed b) q.val.2.val =
      if Bits.answer (ends v) b q then -(d v q.val.1.val * d v q.val.2.val)
      else d v q.val.1.val * d v q.val.2.val := by
  rw [signed_d b hv,signed_d b hv,on_vertex,on_vertex]
  simp only [Bits.answer,ends]
  have aux (x y : Bool) (a c : ℝ) :
      (if x then -a else a) * (if y then -c else c) =
        if x ^^ y then -(a*c) else a*c := by
    cases x <;> cases y <;> simp
  exact aux _ _ _ _

lemma properSide (hv : v ∅ = 0) (A : Vertex v) : A.val ≠ ∅ ∧ A.val ≠ univ := by
  constructor <;> intro h <;> apply A.property <;> simp [d,h,hv]

lemma probe_partition (hv : v ∅ = 0) (q : Probe v) :
    Partition [q.val.1.val,q.val.2.valᶜ,q.val.2.val \ q.val.1.val] :=
  three (properSide hv _).1 (properSide hv _).2 q.property

lemma one_bit (hv : v ∅ = 0) (b c : Signs v) (q : Probe v) :
    result b q = result c q ↔ Bits.answer (ends v) b q = Bits.answer (ends v) c q := by
  unfold result
  rw [probe_iff (same_signed b c hv) (base_change b hv).1 (base_change c hv).1
    (properSide hv q.val.1).1 (properSide hv q.val.2).2 q.property,
    product_bit b q hv,product_bit c q hv]
  have ne := mul_ne_zero q.val.1.property q.val.2.property
  have diff : -(d v q.val.1.val * d v q.val.2.val) ≠ d v q.val.1.val * d v q.val.2.val :=
    fun h => ne (by linarith)
  cases Bits.answer (ends v) b q <;> cases Bits.answer (ends v) c q <;>
    simp [diff,Ne.symm diff]

theorem probes (hv : v ∅ = 0) (b c : Signs v) :
    (∀ q, result b q = result c q) ↔ SameLaw (signed b) (signed c) := by
  constructor
  · intro he
    have base := same_signed b c hv
    apply DataAgree.sufficient
    refine ⟨base.total,base.diff,?_⟩
    intro A B sub
    by_cases eq : A = B
    · rw [eq,←pow_two,←pow_two,base.sq]
    by_cases a : d v A = 0
    · simp [signed_d b hv,signed_d c hv,a]
    by_cases dB : d v B = 0
    · simp [signed_d b hv,signed_d c hv,dB]
    have ss : A ⊂ B := ⟨sub,fun e => eq (Subset.antisymm sub e)⟩
    let q : Probe v := ⟨(⟨A,a⟩,⟨B,dB⟩),ss⟩
    exact (probe_iff base (base_change b hv).1 (base_change c hv).1
      (properSide hv q.val.1).1 (properSide hv q.val.2).2 ss).mp (he q)
  · intro hs q
    exact hs _ (probe_partition hv q) (fun x => (x (q.val.2.val \ q.val.1.val))^2)

section Counting
variable [Fintype P]

lemma compatible (b : Signs v) :
    Bits.Silent (ends v) Finset.univ b ↔
      ∀ A B : Vertex v, edge v A B → b (Quot.mk _ A) = b (Quot.mk _ B) := by
  constructor
  · intro h A B he
    rcases he with sub|eq
    · by_cases e : A.val = B.val
      · rw [show A = B from Subtype.ext e]
      let q : Probe v := ⟨(A,B),⟨sub,fun s => e (Subset.antisymm sub s)⟩⟩
      have ans : xor (b (Quot.mk _ A)) (b (Quot.mk _ B)) = false :=
        h q (Finset.mem_univ _)
      revert ans
      cases b (Quot.mk _ A) <;> cases b (Quot.mk _ B) <;> decide
    · exact congrArg b (Quot.sound eq)
  · intro h q _
    have eq := h q.val.1 q.val.2 (Or.inl q.property.1)
    simp [Bits.answer,ends,eq]

def constantOn : Color v ≃ Bits.Kernel (ends v) Finset.univ where
  toFun c :=
    ⟨Quot.lift (fun A : Vertex v => c (Quot.mk _ A))
      (fun _ _ he => congrArg c (Quot.sound (Or.inr he))),
      (compatible _).mpr fun _ _ he => congrArg c (Quot.sound he)⟩
  invFun b := Quot.lift (fun A : Vertex v => b.val (Quot.mk _ A)) ((compatible _).mp b.property)
  left_inv c := by
    funext q
    induction q using Quot.inductionOn with
    | _ A => rfl
  right_inv b := by
    apply Subtype.ext
    funext q
    induction q using Quot.inductionOn with
    | _ A => rfl

lemma silent_card (v : Game P) :
    Nat.card (Bits.Kernel (ends v) Finset.univ) = 2^Nat.card (Component v) := by
  have fc : Finite (Component v) := Finite.of_surjective (Quot.mk (edge v)) Quot.exists_rep
  rw [Nat.card_congr constantOn.symm,Nat.card_fun]
  simp

/-- A fixed family with r-c questions suffices. No encoding into n
bits, including an adaptive transcript, works unless n+c ≥ r. -/
theorem queries (hv : v ∅ = 0) :
    (∃ T : Finset (Probe v), T.card + Nat.card (Component v) = Nat.card (Split v) ∧
      ∀ b c : Signs v, (∀ q ∈ T, result b q = result c q) ↔ SameLaw (signed b) (signed c)) ∧
    (∀ n (t : Signs v → Fin n → Bool),
      (∀ b c, t b = t c → SameLaw (signed b) (signed c)) →
      Nat.card (Split v) ≤ n + Nat.card (Component v)) := by
  have fs := finite_splits v
  obtain ⟨⟨T,count,ok⟩,lower⟩ := Bits.optimal (ends v) (silent_card v)
  refine ⟨⟨T,count,?_⟩,?_⟩
  · intro b c
    rw [←probes hv b c]
    simp only [one_bit hv]
    exact ok b c
  · intro n t ht
    apply lower n t
    intro b c eq q
    exact (one_bit hv b c q).mp ((probes hv b c).mpr (ht b c eq) q)

/-- Once the full observational class is known, at least one binary
answer per component is necessary. The orientations equivalence attains it. -/
theorem remaining [Nonempty P] (hv : v ∅ = 0) {n : ℕ} (t : Fiber v → Fin n → Bool)
    (ht : Function.Injective t) : Nat.card (Component v) ≤ n := by
  have count := Nat.card_le_card_of_injective t ht
  rw [ambiguity hv,Nat.card_fun] at count
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  simpa using count

end Counting
#print axioms all_signs
#print axioms probes
#print axioms queries
#print axioms remaining
end Identification
