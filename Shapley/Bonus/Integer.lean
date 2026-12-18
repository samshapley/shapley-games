module
public import Shapley.Bonus.Grid
public import Shapley.Bonus.Markers
public import Shapley.Bonus.Monotone

@[expose] public section
open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace Bonus.Lattice

/-!
# The two exact theorems on the integer lattice

Off-grid values of the input rule are immaterial. The proof constructs
a unique rule on all real games satisfying zero and the full bonus test.
The condition on integer games requires comparisons of every positive
integral size. The one-unit example explains the distinction.
-/

variable {P : Type} [Fintype P] [DecidableEq P] {F : Rule P}

def Represents (F : Rule P) (p : Selector P → ℝ≥0∞) : Prop :=
  ∀ v, Grid v → ∀ E : Set (Pay P),
    F.law v E = ∑ σ : Selector P, if award v σ ∈ E then p σ else 0

def ByOrder (F : Rule P) (p : Order P → ℝ≥0∞) : Prop :=
  ∀ v, Grid v → ∀ E : Set (Pay P),
    F.law v E = ∑ π : Order P, if award v (last π) ∈ E then p π else 0

lemma separate (s : Finset (Plan P)) : ∃ z, Grid z ∧ ∀ v ∈ s, Code z v := by
  obtain ⟨z,hz,h⟩ := Binary.simultaneous s
  refine ⟨z,?_,h⟩
  intro T
  obtain ⟨n,hn⟩ := hz T
  exact ⟨n,by simpa using hn⟩

lemma identify (h : Tests F) (hz : StartsZero F) : ∃! p, Represents F p := by
  obtain ⟨c,ic,hc⟩ := separate ({0} : Finset (Plan P))
  have inj := (hc 0 (by simp)).injective
  let p := fun σ => F.law c {award c σ}
  refine ⟨p,?_,?_⟩
  · intro v iv E
    obtain ⟨z,iz,hz'⟩ := separate {c,v}
    have a := code_law h hz iz ic (hz' c (by simp)) (award c '' (award v ⁻¹' E))
    rw [Set.preimage_image_eq _ inj] at a
    rw [code_law h hz iz iv (hz' v (by simp)),←a,image_sum inj]
    simp only [Set.mem_preimage,p]
  · intro q hq
    funext σ
    have e := hq c ic {award c σ}
    simp only [Set.mem_singleton_iff,inj.eq_iff,sum_ite_eq',mem_univ,ite_true] at e
    exact e.symm

lemma lift {p : Selector P → ℝ≥0∞} (rep : Represents F p) :
    ∃ G, Bonus.Represents G p ∧ Agrees F G := by
  have total : ∑ σ, p σ = 1 := by simpa using (rep 0 empty Set.univ).symm
  let G : Rule P :=
    { law := fun v => mix p (award v)
      prob := fun _ => ⟨by simpa [mix_apply] using total⟩ }
  refine ⟨G,fun v E => mix_apply _ _ _,?_⟩
  intro v iv
  ext E _
  exact (rep v iv E).trans (mix_apply _ _ _).symm

lemma restrict_real {G : Rule P} (agree : Agrees F G) (h : Local G) (hz : StartsZero G) :
    Tests F ∧ StartsZero F := by
  refine ⟨?_,(agree 0 empty).trans hz⟩
  intro v iv T a ia ha
  rw [agree v iv,agree _ (iv.add (single T ia))]
  exact h v T a ha

/-- Theorem 2 restricted to integer games, in both directions. -/
theorem representation_iff (F : Rule P) :
    Tests F ∧ StartsZero F ↔ ∃! p, Represents F p := by
  refine ⟨fun h => identify h.1 h.2,?_⟩
  rintro ⟨p,h,_⟩
  obtain ⟨G,g,ag⟩ := lift h
  exact restrict_real ag g.local_zero.1 g.local_zero.2

/-- There is just one way of completing the rule to all real games. -/
theorem extension (h : Tests F) (hz : StartsZero F) :
    ∃! G, Local G ∧ StartsZero G ∧ Agrees F G := by
  obtain ⟨p,hp,uniq⟩ := identify h hz
  obtain ⟨G,g,ag⟩ := lift hp
  refine ⟨G,⟨g.local_zero.1,g.local_zero.2,ag⟩,?_⟩
  rintro H ⟨l,z,a⟩
  obtain ⟨q,rq,_⟩ := Bonus.represent l z
  have e : q = p := uniq q (by
    intro v iv E
    rw [a v iv,rq])
  subst q
  apply Restricted.rule_eq
  funext v
  rw [rq.mix_eq,g.mix_eq]

lemma agree_orders {G : Rule P} (ag : Agrees F G) {p : Order P → ℝ≥0∞}
    (r : Bonus.ByOrder G p) : ByOrder F p := by
  intro v iv E
  rw [ag v iv,r]

/-- With voting, but without symmetry, the law on orders is unique. -/
theorem orders (F : Rule P) :
    Tests F ∧ StartsZero F ∧ Voting F ↔ ∃! p, ByOrder F p := by
  constructor
  · rintro ⟨t,z,v⟩
    obtain ⟨G,⟨l,g,a⟩,_⟩ := extension t z
    have vote : Voting G := by
      intro k
      rw [←a _ (quota_grid k)]
      exact v k
    obtain ⟨p,h⟩ := by_order l g vote
    refine ⟨p,agree_orders a h,?_⟩
    intro q hq
    funext π
    have inj : Function.Injective (fun τ : Order P => award pairs (last τ)) := by
      intro τ ρ e
      dsimp only at e
      ext i
      exact Nat.cast_injective (R:=ℝ) (by rw [←ranks,←ranks,congrFun e i])
    have aux (τ : Order P) : award pairs (last τ) = award pairs (last π) ↔ τ = π :=
      inj.eq_iff
    have d := hq pairs pairs_grid {award pairs (last π)}
    rw [a _ pairs_grid,h.rank_mass] at d
    simpa [aux] using d.symm
  · rintro ⟨p,h,_⟩
    have total : ∑ π, p π = 1 := by simpa using (h 0 empty Set.univ).symm
    let G : Rule P :=
      { law := fun v => mix p (fun π => award v (last π))
        prob := fun _ => ⟨by simpa [mix_apply] using total⟩ }
    have r : Bonus.ByOrder G p := fun _ _ => mix_apply _ _ _
    have a : Agrees F G := by
      intro v iv
      ext E _
      rw [h v iv,r]
    obtain ⟨l,z,v⟩ := r.tests
    obtain ⟨t,z'⟩ := restrict_real a l z
    refine ⟨t,z',?_⟩
    intro k
    rw [a _ (quota_grid k)]
    exact v k

/-- Theorem 1 with symmetry, with every comparison confined to the lattice. -/
theorem characterization (F : Rule P) :
    StartsZero F ∧ Tests F ∧ Voting F ∧ Symmetric F ↔ Agrees F (randomOrder P) := by
  constructor
  · rintro ⟨z,h,v,s⟩
    obtain ⟨G,⟨l,hz,a⟩,_⟩ := extension h z
    have eq : G = randomOrder P := by
      apply (Bonus.characterization G).mp
      refine ⟨hz,l,?_,?_⟩
      · intro k
        rw [←a _ (quota_grid k)]
        exact v k
      · intro e E
        rw [←a _ pairs_grid]
        exact s e E
    exact eq ▸ a
  · intro a
    obtain ⟨z,h,v,s⟩ := (Bonus.characterization (randomOrder P)).mpr rfl
    obtain ⟨t,g⟩ := restrict_real a h z
    refine ⟨g,t,?_,?_⟩
    · intro k
      rw [a _ (quota_grid k)]
      exact v k
    · intro e E
      rw [a _ pairs_grid]
      exact s e E

#print axioms representation_iff
#print axioms extension
#print axioms orders
#print axioms characterization
end Bonus.Lattice
