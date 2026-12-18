module
public import Shapley.Bonus.Decoding

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Bonus.Games

/-!
# Probabilities in a fixed direction of the cube

At a game with distinct increments in each direction, observing a
player's payment identifies the predecessor set for that player.
-/

open OrderRisk (before)
open OrderRisk.Labels (Others population)
open Identification.Cube (inc)
open Risk.Balance (Draw atom predSet image_some pred_probability)
variable {P : Type} [Fintype P] [DecidableEq P] {v : Game P}

def mass (n k : ℕ) := 1 / ((((n-1:ℕ):ℝ) + 1) * (n-1).choose k)

lemma middle (n : ℕ) : mass n ((n-1)/2) = least n := by rw [least,div_div,mass]

lemma transport (i : P) (π : Draw (Others i)) :
    before i (OrderRisk.Labels.orders (Equiv.optionSubtypeNe i) π) =
      ((predSet π).image some).map (Equiv.optionSubtypeNe i).toEmbedding := by
  rw [image_some,OrderRisk.Labels.prior]
  rfl

lemma size (i : P) (π : Draw (Others i)) :
    (before i (OrderRisk.Labels.orders (Equiv.optionSubtypeNe i) π)).card =
      (predSet π).card := by
  rw [transport,card_map,card_image_of_injective _ (Option.some_injective _)]

lemma transport_eq (i : P) (π τ : Draw (Others i)) :
    before i (OrderRisk.Labels.orders (Equiv.optionSubtypeNe i) π) =
      before i (OrderRisk.Labels.orders (Equiv.optionSubtypeNe i) τ) ↔ predSet π = predSet τ := by
  rw [transport,transport,(map_injective _).eq_iff]
  constructor
  · intro h
    ext x
    simpa using (show some x ∈ (predSet π).image some ↔ some x ∈ (predSet τ).image some by rw [h])
  intro h
  rw [h]

lemma predecessor (i : P) (τ : Order P) :
    (𝔼 π : Order P, if before i π = before i τ then (1:ℝ) else 0) =
      mass (Fintype.card P) (before i τ).card := by
  let e := OrderRisk.Labels.orders (Equiv.optionSubtypeNe i)
  obtain ⟨ρ,rfl⟩ := e.surjective τ
  have n : Fintype.card P - 1 = Fintype.card (Others i) := by have := population i; omega
  rw [mass,n,show (before i (e ρ)).card = (predSet ρ).card from size i ρ,←pred_probability]
  symm
  apply Fintype.expect_equiv e
  intro π
  simp only [atom,e,transport_eq]

lemma Generic.distinct (h : Generic v) (i : P) (A B : Finset P) (a : i ∉ A) (b : i ∉ B)
    (eq : inc v.val i A = inc v.val i B) : A = B := by
  by_contra ne
  obtain ⟨δ,pos,g⟩ := Identification.Cube.margin h
  have c := Identification.Cube.gaps_distinct (g 0 pos.le) le_rfl i A B a b ne
  change 2 * 0 < |inc v.val i A - inc v.val i B| at c
  simp [eq] at c

lemma frequency (h : Generic v) (i : P) (A : Finset P) (a : i ∉ A) :
    observed v i (inc v.val i A) = mass (Fintype.card P) A.card := by
  obtain ⟨τ,rfl⟩ := Identification.Cube.realizes a
  rw [formula,←predecessor i τ]
  apply Finset.expect_congr rfl
  intro π _
  have b : i ∉ before i π := by simp [before]
  have e : OrderRisk.marginal v.val i π = inc v.val i (before i τ) ↔
      before i π = before i τ :=
    ⟨h.distinct i _ _ b a,fun eq => congrArg (inc v.val i) eq⟩
  simp only [e]

#print axioms predecessor
#print axioms frequency
end Bonus.Games
