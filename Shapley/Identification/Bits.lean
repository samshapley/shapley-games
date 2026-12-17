module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Identification.Bits

/-!
# Counting pairwise sign queries

Each query reports whether two bits differ. A query whose answer is
not already forced halves the number of assignments compatible with
the all-zero transcript. This proves both the exact nonadaptive upper
bound and a lower bound for arbitrary binary transcripts.
-/

variable {V Q : Type} (e : Q → V × V)

def add (a b : V → Bool) (i : V) := xor (a i) (b i)

def answer (a : V → Bool) (q : Q) := xor (a (e q).1) (a (e q).2)

def Silent (S : Finset Q) (a : V → Bool) := ∀ q ∈ S, answer e a q = false

abbrev Kernel (S : Finset Q) := {a : V → Bool // Silent e S a}

lemma answer_add (a b : V → Bool) (q : Q) :
    answer e (add a b) q = xor (answer e a q) (answer e b q) := by
  unfold answer add
  cases a (e q).1 <;> cases a (e q).2 <;> cases b (e q).1 <;> cases b (e q).2 <;> rfl

lemma twice (a b : V → Bool) : add a (add a b) = b := by
  funext i
  unfold add
  cases a i <;> cases b i <;> rfl

lemma agree (a b : V → Bool) (q : Q) :
    answer e (add a b) q = false ↔ answer e a q = answer e b q := by
  rw [answer_add]
  cases answer e a q <;> cases answer e b q <;> simp

lemma silent_insert (q : Q) (S : Finset Q) (a : V → Bool) :
    Silent e (insert q S) a ↔ answer e a q = false ∧ Silent e S a := by
  simp [Silent]

variable {e} {S : Finset Q} {q : Q}

lemma silent_add {a b : V → Bool} (ha : Silent e S a) (hb : Silent e S b) :
    Silent e S (add a b) := fun t ht => (agree e a b t).mpr ((ha t ht).trans (hb t ht).symm)

def normalize (d a : V → Bool) (t : Bool) := if t then add d a else a

lemma normalize_twice (d a : V → Bool) (t : Bool) :
    normalize d (normalize d a t) t = a := by
  cases t <;> simp [normalize,twice]

lemma keep {d a : V → Bool} (hd : Silent e S d) (ha : Silent e S a) (t : Bool) :
    Silent e S (normalize d a t) := by
  cases t
  · exact ha
  · exact silent_add hd ha

lemma response {d : V → Bool} (hd : answer e d q = true) (a : V → Bool) (t : Bool) :
    answer e (normalize d a t) q = xor t (answer e a q) := by
  cases t <;> simp [normalize,answer_add,hd]

def halve (d : V → Bool) (hd : Silent e S d) (test : answer e d q = true) :
    Kernel e S ≃ Bool × Kernel e (insert q S) where
  toFun a := ⟨answer e a.val q, ⟨normalize d a.val (answer e a.val q),
    (silent_insert e q _ _).mpr ⟨by rw [response test]; simp,keep hd a.property _⟩⟩⟩
  invFun b := ⟨normalize d b.2.val b.1,
    keep hd ((silent_insert e q S _).mp b.2.property).2 _⟩
  left_inv a := Subtype.ext (normalize_twice _ _ _)
  right_inv := by
    rintro ⟨t,⟨a,ha⟩⟩
    have eq : answer e (normalize d a t) q = t := by
      rw [response test,((silent_insert e q _ _).mp ha).1]
      cases t <;> rfl
    apply Prod.ext
    · exact eq
    · apply Subtype.ext
      change normalize d (normalize d a t) (answer e (normalize d a t) q) = a
      rw [eq,normalize_twice]

variable (e)

/-- A minimum collection of informative queries, without graph algorithms. -/
theorem thin [Finite V] (S : Finset Q) :
    ∃ T : Finset Q, T ⊆ S ∧ (∀ a, Silent e T a ↔ Silent e S a) ∧
      2^T.card * Nat.card (Kernel e S) = 2^Nat.card V := by
  induction S using Finset.induction_on with
  | empty =>
    have f : Kernel e ∅ ≃ (V → Bool) :=
      ⟨Subtype.val,fun a => ⟨a,by simp [Silent]⟩,fun _ => rfl,fun _ => rfl⟩
    refine ⟨∅,Subset.rfl,fun _ => Iff.rfl,?_⟩
    rw [Nat.card_congr f,Nat.card_fun]
    simp
  | @insert q S hn ih =>
    obtain ⟨T,sub,h,equal⟩ := ih
    by_cases has : ∃ a, Silent e S a ∧ answer e a q = true
    · obtain ⟨d,hd,hq⟩ := has
      refine ⟨insert q T,insert_subset_insert q sub,?_,?_⟩
      · intro a
        simp only [silent_insert,h]
      · rw [Nat.card_congr (halve d hd hq),Nat.card_prod,show Nat.card Bool = 2 by simp] at equal
        rw [card_insert_of_notMem (fun g => hn (sub g)),pow_succ,mul_assoc]
        exact equal
    · have he : Silent e (insert q S) = Silent e S := by
        funext a
        apply propext
        rw [silent_insert]
        exact ⟨And.right,fun h => ⟨Bool.eq_false_iff.mpr fun y => has ⟨a,h,y⟩,h⟩⟩
      refine ⟨T,sub.trans (subset_insert _ _),by rw [he]; exact h,?_⟩
      unfold Kernel
      rw [he]
      exact equal

/-- Equal transcripts must imply equal answers to every probe.
This includes adaptive protocols padded to a fixed worst-case length. -/
theorem transcript [Finite V] [Fintype Q] (n : ℕ) (t : (V → Bool) → Fin n → Bool)
    (h : ∀ a b, t a = t b → ∀ q, answer e a q = answer e b q) :
    2^Nat.card V ≤ 2^n * Nat.card (Kernel e univ) := by
  let representative := Function.invFun t
  have ok (a : V → Bool) : t (representative (t a)) = t a :=
    Function.invFun_eq ⟨a,rfl⟩
  let encode (a : V → Bool) : (Fin n → Bool) × Kernel e univ :=
    (t a,⟨add (representative (t a)) a,
      fun q _ => (agree e _ _ q).mpr (h _ _ (ok a) q)⟩)
  have inj : Function.Injective encode := by
    intro a b he
    have e₁ : t a = t b := congrArg Prod.fst he
    have e₂ : add (representative (t a)) a = add (representative (t b)) b :=
      congrArg (fun x => x.2.val) he
    rw [e₁] at e₂
    exact (twice _ _).symm.trans ((congrArg (add (representative (t b))) e₂).trans (twice _ _))
  have count := Nat.card_le_card_of_injective encode inj
  rw [Nat.card_fun,Nat.card_prod,Nat.card_fun] at count
  simpa only [Nat.card_fin,show Nat.card Bool = 2 by simp] using count

theorem optimal [Finite V] [Fintype Q] {c : ℕ} (hc : Nat.card (Kernel e univ) = 2^c) :
    (∃ T : Finset Q, T.card + c = Nat.card V ∧
      ∀ a b, (∀ q ∈ T, answer e a q = answer e b q) ↔ ∀ q, answer e a q = answer e b q) ∧
    (∀ n (t : (V → Bool) → Fin n → Bool),
      (∀ a b, t a = t b → ∀ q, answer e a q = answer e b q) → Nat.card V ≤ n+c) := by
  obtain ⟨T,_,he,card⟩ := thin e univ
  rw [hc,←pow_add] at card
  constructor
  · refine ⟨T,(pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective card,?_⟩
    intro a b
    simpa only [Silent,agree,mem_univ,forall_true_left] using he (add a b)
  · intro n t ht
    have h := transcript e n t ht
    rw [hc,←pow_add] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h

#print axioms optimal
end Identification.Bits
