module
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Algebra.BigOperators.ModEq
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Dist
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
namespace Risk.Balance

/-!
# Splitting the Shapley predecessor mass

Let m be the number of other players. Multiplication by (m+1)L
gives each level mass L. Every atom on level k has integer weight w k.
We find a choice of atoms of mass floor(mL/2) outside level zero.
-/

def low (m : ℕ) := range (m/2 + 1)
def L (m : ℕ) := (low m).lcm m.choose
def w (m k : ℕ) := L m / m.choose k

lemma mem_low {m k : ℕ} : k ∈ low m ↔ k ≤ m/2 := by simp [low]

lemma Lpos (m : ℕ) : 0 < L m := by
  apply Nat.pos_of_ne_zero
  rw [L, Finset.lcm_ne_zero_iff]
  intro k hk e
  rw [mem_low] at hk
  exact (Nat.choose_pos (by omega : k ≤ m)).ne' e

lemma divides {m k : ℕ} (hk : k ≤ m) : m.choose k ∣ L m := by
  by_cases h : k ≤ m/2
  · exact dvd_lcm (mem_low.mpr h)
  · rw [←Nat.choose_symm hk]
    exact dvd_lcm (mem_low.mpr (by omega))

lemma full_lcm (m : ℕ) : L m = (Icc 1 m).lcm m.choose := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro k hk
    rw [mem_low] at hk
    by_cases he : k = 0
    · simp [he]
    · exact dvd_lcm (mem_Icc.mpr (by omega))
  · exact Finset.lcm_dvd (fun _ hk => divides (mem_Icc.mp hk).2)

lemma complete {m k : ℕ} (hk : k ≤ m) : w m k * m.choose k = L m :=
  Nat.div_mul_cancel (divides hk)

/-- The only positive common divisor of all integer weights is one. -/
lemma coprime (m g : ℕ) (h : ∀ k ∈ low m, g ∣ w m k) : g = 1 := by
  have hgl : g ∣ L m := by simpa [w] using h 0 (mem_low.mpr (Nat.zero_le _))
  have hp := Lpos m
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgl hp
  have dl : L m ∣ L m / g := by
    apply Finset.lcm_dvd
    intro k hk
    obtain ⟨v,hv⟩ := h k hk
    have e := complete (m:=m) (k:=k) (by rw [mem_low] at hk; omega)
    rw [hv,mul_assoc] at e
    refine ⟨v,?_⟩
    conv_lhs => rw [←e,Nat.mul_div_cancel_left _ hg]
    rw [mul_comm]
  have e := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hp hgl) hg) dl
  by_contra bad
  exact (Nat.div_lt_self hp (by omega : 1 < g)).not_ge e


lemma spanning (m : ℕ) :
    ∃ b : ℕ → ℤ, ∑ k ∈ low m, (w m k : ℤ)*b k = 1 := by
  let g := (low m).gcd (fun k => (w m k : ℤ))
  have h (k : ℕ) (hk : k ∈ low m) : g.natAbs ∣ w m k := by
    have e : g ∣ (w m k : ℤ) := Finset.gcd_dvd hk
    simpa using (Int.natAbs_dvd_natAbs.mpr e)
  have hg : g = 1 ∨ g = -1 := by
    have eq := coprime m g.natAbs h
    omega
  obtain ⟨b,hb⟩ := Finset.gcd_eq_sum_mul (low m) (fun k => (w m k : ℤ))
  change g = _ at hb
  rcases hg with e|e
  · exact ⟨b,hb.symm.trans e⟩
  · refine ⟨fun k => -b k,?_⟩
    simp only [mul_neg,sum_neg_distrib,←hb,e,neg_neg]

/-- Reduce the Bézout coefficients in each level separately. -/
lemma residues (m t : ℕ) :
    ∃ j : ℕ → ℕ, (∀ k ∈ low m, j k < m.choose k) ∧
      (∑ k ∈ low m, w m k * j k) ≡ t [MOD L m] := by
  obtain ⟨b,hb⟩ := spanning m
  let j := fun k => (((t : ℤ)*b k) % (m.choose k : ℤ)).toNat
  have pos (k : ℕ) (hk : k ∈ low m) : (0 : ℤ) < m.choose k := by
    rw [mem_low] at hk
    exact_mod_cast Nat.choose_pos (by omega : k ≤ m)
  have ej (k : ℕ) (hk : k ∈ low m) : (j k : ℤ) = ((t : ℤ)*b k) % (m.choose k : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (pos k hk).ne')
  refine ⟨j,?_,?_⟩
  · intro k hk
    have e := Int.emod_lt_of_pos ((t : ℤ)*b k) (pos k hk)
    rw [←ej k hk] at e
    exact_mod_cast e
  · rw [←Int.natCast_modEq_iff]
    push_cast
    have c : (∑ k ∈ low m, (w m k : ℤ)*(j k : ℤ)) ≡
        (∑ k ∈ low m, (w m k : ℤ)*(t*b k)) [ZMOD (L m : ℤ)] := by
      apply Int.ModEq.sum
      intro k hk
      rw [ej k hk,Int.modEq_iff_dvd]
      have hk' := mem_low.mp hk
      have e : (w m k : ℤ)*(m.choose k : ℤ) = (L m : ℤ) :=
        by exact_mod_cast complete (m:=m) (k:=k) (by omega)
      refine ⟨((t:ℤ)*b k) / (m.choose k : ℤ),?_⟩
      rw [←e]
      linear_combination -(w m k:ℤ) * Int.emod_add_mul_ediv ((t:ℤ)*b k) (m.choose k : ℤ)
    have e : (∑ k ∈ low m, (w m k : ℤ)*(t*b k)) = t := by
      simp only [mul_left_comm (w m _ : ℤ) (t:ℤ),←mul_sum,hb,mul_one]
    rwa [e] at c


/-- The desired atom counts exist for every row, including m=1. -/
theorem split (m : ℕ) :
    ∃ f : ℕ → ℕ, (∀ k, f k ≤ m.choose k) ∧
      ∑ k ∈ Icc 1 m, w m k * f k = m * L m / 2 := by
  let t := m * L m / 2
  let S := Icc 1 (m/2)
  let T := Icc (m/2+1) m
  obtain ⟨j,hj,eq⟩ := residues m t
  have h0 := hj 0 (by simp [mem_low])
  have j0 : j 0 = 0 := by simpa using h0
  have l : low m = insert 0 S := by
    ext k
    simp [S,mem_low]
    omega
  have n0 : 0 ∉ S := by simp [S]
  rw [l,sum_insert n0,j0,mul_zero,zero_add] at eq
  let x := ∑ k ∈ S, w m k * j k
  have le : x ≤ t := by
    have h : x ≤ ∑ _ ∈ S, L m := by
      apply sum_le_sum
      intro k hk
      have hle := (mem_Icc.mp hk).2
      exact (Nat.mul_le_mul_left _ (hj k (mem_low.mpr hle)).le).trans_eq
        (complete (by omega))
    have e : S.card = m/2 := by simp [S,Nat.card_Icc]
    rw [sum_const,smul_eq_mul,e] at h
    apply h.trans
    unfold t
    have h' := Nat.mul_le_mul_right (L m) (show 2*(m/2) ≤ m by omega)
    rw [mul_assoc] at h'
    omega
  obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' le).mp eq
  have nt : T.card = m - m/2 := by simp [T,Nat.card_Icc]
  have hrt : r ≤ T.card := by
    apply le_of_mul_le_mul_left _ (Lpos m)
    rw [←hr,nt]
    have h := Nat.mul_le_mul_left (L m) (show m ≤ 2 * (m-m/2) by omega)
    rw [mul_comm (L m) m,←mul_assoc,mul_comm (L m) 2,mul_assoc] at h
    unfold t
    omega
  obtain ⟨F,hF,hrF⟩ := exists_subset_card_eq hrt
  let f := fun k => if k ∈ S then j k else if k ∈ F then m.choose k else 0
  have union : Icc 1 m = S ∪ T := by
    ext k
    simp only [mem_union,mem_Icc,S,T]
    omega
  have hd : Disjoint S T := by
    apply disjoint_left.mpr
    intro k hs ht
    have h1 := (mem_Icc.mp hs).2
    have h2 := (mem_Icc.mp ht).1
    omega
  refine ⟨f,?_,?_⟩
  · intro k
    unfold f
    split
    · rename_i h
      exact (hj k (mem_low.mpr (mem_Icc.mp h).2)).le
    · split <;> simp
  · have s : ∑ k ∈ S, w m k * f k = x := by
      exact sum_congr rfl (fun k hk => by simp [f,hk])
    have u : ∑ k ∈ T, w m k * f k = L m * r := by
      calc
        _ = ∑ k ∈ T, if k ∈ F then L m else 0 := by
          apply sum_congr rfl
          intro k hk
          have ns := disjoint_right.mp hd hk
          simp [f,ns,mul_ite,complete (mem_Icc.mp hk).2]
        _ = _ := by
          rw [←sum_filter,show T.filter (· ∈ F) = F by ext; simp; exact fun h => hF h,
            sum_const,smul_eq_mul,hrF,mul_comm]
    rw [union,sum_union hd,s,u,←hr]
    exact Nat.add_sub_of_le le


/-- Adjacent coefficients in row m add to one coefficient in row m+1. -/
lemma odd_row (m : ℕ) :
    (∀ k ≤ m, ¬2 ∣ m.choose k) ↔ ∃ q : ℕ, m+1 = 2^q := by
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro h
    refine ⟨_,Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat
      (p:=2) (Nat.succ_pos m) ?_⟩
    rintro (_|k) hk
    · simp at hk
    rw [mem_Icc] at hk
    have a := h k (by omega)
    have b := h (k+1) (by omega)
    rw [Nat.modEq_zero_iff_dvd,Nat.choose_succ_succ,Nat.succ_eq_add_one]
    omega
  · rintro ⟨q,e⟩ k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have t : 2 ∣ (m+1).choose (k+1) := by
        rw [e]
        exact Nat.prime_two.dvd_choose_pow (by omega) (by omega)
      rw [Nat.choose_succ_succ,Nat.succ_eq_add_one] at t
      have u := ih (by omega)
      omega

lemma L_odd (m : ℕ) : ¬ 2 ∣ L m ↔ ∀ k ≤ m, ¬ 2 ∣ m.choose k := by
  constructor
  · exact fun h k hk d => h (d.trans (divides hk))
  · intro h e
    have hp : L m ∣ ∏ k ∈ low m, m.choose k :=
      Finset.lcm_dvd (fun k hk => Finset.dvd_prod_of_mem _ hk)
    obtain ⟨k,hk,he⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp (e.trans hp)
    rw [mem_low] at hk
    exact h k (by omega) he

theorem exceptional {m : ℕ} (hm : 0 < m) :
    (m * L m) % 2 = 1 ↔ ∃ q : ℕ, m+1 = 2^q := by
  rw [←odd_row,←L_odd]
  have h : m ∣ L m := by simpa using divides (show 1 ≤ m from hm)
  constructor
  · exact fun e d => by have a := dvd_mul_of_dvd_right d m; omega
  · intro ne
    have he : ¬ 2 ∣ m := fun d => ne (d.trans h)
    have a : ¬ 2 ∣ m*L m := fun d => ne ((Nat.prime_two.dvd_mul.mp d).resolve_left he)
    omega

/-- The imbalance measured in integer units of 1 / ((m+1)L). -/
def gap (m x : ℕ) : ℕ := Nat.dist (2*x) (m * L m)

theorem integer_balance (m : ℕ) :
    IsLeast {a | ∃ f : ℕ → ℕ, (∀ k, f k ≤ m.choose k) ∧
      gap m (∑ k ∈ Icc 1 m, w m k * f k) = a} ((m*L m)%2) := by
  obtain ⟨f,hf,he⟩ := split m
  refine ⟨⟨f,hf,?_⟩,?_⟩
  · rw [he,gap,Nat.dist]
    omega
  · rintro _ ⟨g,_,rfl⟩
    rw [gap,Nat.dist]
    omega

#print axioms split
#print axioms integer_balance
#print axioms exceptional
end Risk.Balance
