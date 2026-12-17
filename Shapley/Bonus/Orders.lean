module
public import Shapley.Bonus.Quotas

@[expose] public section
open MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section
namespace Bonus
variable {P : Type} [Fintype P] [DecidableEq P]

/-!
# The random-order allocation law

This is an equality of probability measures on the entire vector of
payments. The sample is a uniformly random bijection from players to ranks.
No independence between coordinates is imposed.
-/

/-- Nonnegative payments in the n anonymous voting games. -/
def Voting (F : Rule P) : Prop :=
  ∀ k, ∀ᵐ x ∂F.law (quota k), ∀ i, 0 ≤ x i

/-- Exchangeability only in the game paying one for every pair present. -/
def Symmetric (F : Rule P) : Prop :=
  ∀ (e : Equiv.Perm P) (E : Set (Pay P)),
    F.law pairs ((fun x => x ∘ e) ⁻¹' E) = F.law pairs E

def ByOrder (F : Rule P) (r : Order P → ℝ≥0∞) : Prop :=
  ∀ (v : Plan P) (E : Set (Pay P)),
    F.law v E = ∑ π : Order P, if award v (last π) ∈ E then r π else 0

lemma positive_good {F : Rule P} {p : Selector P → ℝ≥0∞} (rep : Represents F p)
    (vote : Voting F) (σ : Selector P) (ne : p σ ≠ 0) : Good σ := by
  intro k
  by_contra bad
  apply ne
  have zero := ae_iff.mp (vote k)
  rw [rep] at zero
  have each := (sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)).mp zero σ (mem_univ _)
  have mem : award (quota k) σ ∈ {x : Pay P | ¬ ∀ i, 0 ≤ x i} := bad
  rw [ite_eq_left mem] at each
  exact each

lemma by_order {F : Rule P} (h : Local F) (z : StartsZero F) (v : Voting F) :
    ∃ r, ByOrder F r := by
  obtain ⟨p,hp,_⟩ := represent h z
  refine ⟨fun π => p (last π),?_⟩
  intro a E
  rw [hp]
  symm
  refine Fintype.sum_of_injective last inj_last _ _ ?_ (fun _ => rfl)
  intro σ no
  have e : p σ = 0 := by
    by_contra g
    exact no (order_of_good (positive_good hp v σ g))
  simp [e]

lemma ByOrder.total {F : Rule P} {r : Order P → ℝ≥0∞} (h : ByOrder F r) :
    ∑ π, r π = 1 := by simpa using (h 0 Set.univ).symm

lemma ByOrder.rank_mass {F : Rule P} {r : Order P → ℝ≥0∞} (h : ByOrder F r) (π : Order P) :
    F.law pairs {award pairs (last π)} = r π := by
  have inj : Function.Injective (fun τ : Order P => award pairs (last τ)) := by
    intro τ ρ e
    dsimp only at e
    ext i
    exact Nat.cast_injective (R:=ℝ) (by rw [←ranks,←ranks,congrFun e i])
  rw [h]
  have iff (τ : Order P) : award pairs (last τ) = award pairs (last π) ↔ τ = π :=
    inj.eq_iff
  simp [iff]

lemma ByOrder.tests {F : Rule P} {r : Order P → ℝ≥0∞} (h : ByOrder F r) :
    Local F ∧ StartsZero F ∧ Voting F := by
  have ll (v : Plan P) : F.law v = mix r (fun π => award v (last π)) := by
    ext E _
    rw [h,mix_apply]
  refine ⟨?_,?_,?_⟩
  · intro v T a _
    rw [ll,ll]
    apply match_mix
    intro π
    exact ⟨last π T,by rw [award_add,award_single]⟩
  · unfold StartsZero
    ext E _
    rw [h,Measure.dirac_apply]
    by_cases e : (0 : Pay P) ∈ E <;> simp [e,h.total]
  · intro k
    apply ae_iff.mpr
    rw [h]
    apply sum_eq_zero
    intro π _
    have e : ∀ i, 0 ≤ award (quota k) (last π) i :=
      (good_iff _).mpr ⟨π,rfl⟩ k
    simp [e]

/-- Removing symmetry allows one arbitrary, uniquely identified law on orders. -/
theorem orders (F : Rule P) :
    Local F ∧ StartsZero F ∧ Voting F ↔ ∃! r, ByOrder F r := by
  constructor
  · rintro ⟨h,z,v⟩
    obtain ⟨r,hr⟩ := by_order h z v
    exact ⟨r,hr,fun r' h' => funext fun π => (h'.rank_mass π).symm.trans (hr.rank_mass π)⟩
  · rintro ⟨_,h,_⟩
    exact h.tests

def uniform (P : Type) [Fintype P] [DecidableEq P] : ℝ≥0∞ :=
  (Fintype.card (Order P) : ℝ≥0∞)⁻¹

lemma exchangeable {F : Rule P} {r : Order P → ℝ≥0∞} (h : ByOrder F r)
    (s : Symmetric F) : r = fun _ => uniform P := by
  have eq (π τ : Order P) : r π = r τ := by
    let e := π.trans τ.symm
    have a : ((fun x : Pay P => x ∘ e.symm) ⁻¹' {award pairs (last τ)}) =
        {award pairs (last π)} := by
      ext x
      simp only [Set.mem_preimage,Set.mem_singleton_iff]
      constructor
      · intro he
        funext i
        have g := congrFun he (e i)
        simpa [ranks,e] using g
      · rintro rfl
        funext i
        simp [ranks,e]
    rw [←h.rank_mass π,←h.rank_mass τ,←a,s]
  funext π
  have total := h.total
  have c : (∑ _ : Order P, r π) = 1 := by
    rw [←total]
    exact sum_congr rfl (fun τ _ => eq π τ)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at c
  exact ENNReal.eq_inv_of_mul_eq_one_left c

lemma uniform_sym {F : Rule P} (h : ByOrder F (fun _ => uniform P)) : Symmetric F := by
  intro e E
  rw [h,h]
  refine Fintype.sum_equiv (e.symm.equivCongr (Equiv.refl _)) _ _ ?_
  intro π
  have a : award pairs (last π) ∘ e =
      award pairs (last ((e.symm.equivCongr (Equiv.refl _)) π)) := by
    funext i
    simp [ranks]
  simp only [Set.mem_preimage,a]


/-- Marginal contributions to coalition worths in a given order. -/
def marginal (v : Plan P) (π : Order P) : Pay P := fun i =>
  worth v (insert i (prior π i)) - worth v (prior π i)

lemma marginal_eq (v : Plan P) (π : Order P) : marginal v π = award v (last π) :=
  funext fun i => (award_marginal v π i).symm

lemma uniform_total (P : Type) [Fintype P] [DecidableEq P] :
    (∑ _ : Order P, uniform P) = 1 := by
  have ne : Nonempty (Order P) := ⟨Fintype.equivFin P⟩
  rw [sum_const,card_univ,nsmul_eq_mul,uniform]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

/-- The entire payout distribution for a uniform order, including dependence. -/
def randomOrder (P : Type) [Fintype P] [DecidableEq P] : Rule P where
  law v := mix (fun _ => uniform P) (marginal v)
  prob v := ⟨by simpa [mix_apply] using uniform_total P⟩

lemma uniform_by_order (F : Rule P) :
    ByOrder F (fun _ => uniform P) ↔ F = randomOrder P := by
  constructor
  · intro h
    have e : F.law = (randomOrder P).law := by
      funext v
      ext E _
      simp only [randomOrder,mix_apply,marginal_eq]
      exact h v E
    cases F
    cases h' : randomOrder P
    rw [h'] at e
    dsimp only at e
    cases e
    rfl
  · rintro rfl v E
    simp only [randomOrder,mix_apply,marginal_eq]

/-- The four axioms are equivalent to equality with the uniform-order rule. -/
theorem characterization (F : Rule P) :
    StartsZero F ∧ Local F ∧ Voting F ∧ Symmetric F ↔ F = randomOrder P := by
  rw [←uniform_by_order]
  constructor
  · rintro ⟨z,h,v,s⟩
    obtain ⟨r,hr⟩ := by_order h z v
    rwa [←exchangeable hr s]
  · intro h
    exact ⟨h.tests.2.1,h.tests.1,h.tests.2.2,uniform_sym h⟩

#print axioms orders
#print axioms characterization
end Bonus
