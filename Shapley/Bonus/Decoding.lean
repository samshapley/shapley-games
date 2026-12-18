module
public import Shapley.Bonus.Atoms
public import Shapley.Bonus.Variation

@[expose] public section
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace Bonus.Games

/-!
# Recovery with errors in individual probabilities

The payment labels are real numbers and are read exactly. The reported
probability at each label can be wrong, including at a label that never
occurs. This error model differs from movement of the labels, which is
covered by the Hausdorff theorem.
-/

open Identification.Cube (genericSet)
variable {P : Type} [Fintype P] [DecidableEq P] {v w : Game P} {r : ℝ} {t : Table P}

def Fits (v : Game P) (t : Table P) (r : ℝ) : Prop :=
  ∀ i z, |t i z - observed v i z| ≤ r

def read (t : Table P) (i : P) : Set ℝ := {z | least (Fintype.card P)/2 < t i z}

theorem decode (h : Fits v t r) (small : 2*r < least (Fintype.card P)) (i : P) :
    read t i = possible v i := by
  ext z
  have ⟨l,u⟩ := abs_le.mp (h i z)
  change least (Fintype.card P)/2 < t i z ↔ z ∈ possible v i
  rcases dichotomy v i z with ⟨a,b⟩|⟨a,b⟩
  · exact iff_of_true (by linarith) a
  exact iff_of_false (by linarith) a

def space (v : Game P) : Identification.Cube.Space P := ⟨v.val,v.property⟩

def Generic (v : Game P) : Prop := space v ∈ genericSet P

def Same (v w : Game P) : Prop :=
  w.val = v.val ∨ w.val = Identification.Cube.dual v.val

theorem identify (g : Generic v) (a : Fits v t r) (b : Fits w t r)
    (small : 2*r < least (Fintype.card P)) : Same v w := by
  apply (Identification.Cube.generic_iff g w.property).mp
  exact fun i => (decode a small i).symm.trans (decode b small i)

/-- Total variation is sufficient but unnecessary for a bound on the
reported probability of each individual payment. -/
theorem tv_fits {μ : Measure (Pay P)} (hr : 0 ≤ r)
    (h : Stability.tv μ (uniformLaw v) ≤ ENNReal.ofReal r) :
    Fits v (frequencies μ) r := by
  intro i z
  apply (ENNReal.ofReal_le_ofReal_iff hr).mp
  apply le_trans _ h
  unfold Stability.tv
  exact le_iSup_of_le {x : Pay P | x i = z} (le_iSup_of_le (event i z) le_rfl)

open Stability in
theorem noisy_tests {F : Lottery P} {ε γ δ : ℝ≥0∞}
    (l : LocalError (pull F) ε) (hz : ZeroLaw F) (hq : VotingError (pull F) γ)
    (hs : tv (F.law (countPairs P)) (averaged (F.law (countPairs P))) ≤ δ)
    (hr : 0 ≤ r)
    (cost : (2*(Fintype.card P : ℝ≥0∞)+5) *
        (((2^(Fintype.card P)-1:ℕ) : ℝ≥0∞) * ε) + Fintype.card P*γ + δ ≤ ENNReal.ofReal r)
    (v : Game P) :
    Fits v (frequencies (F.law v)) r := by
  apply tv_fits hr
  obtain ⟨a,rfl⟩ := coordinates.surjective v
  have s : tv ((pull F).law pairs) (averaged ((pull F).law pairs)) ≤ δ := by
    simp only [pull,in_pairs]
    exact hs
  have h := variation l ((zero_iff F).mpr hz) hq s a
  apply le_trans h
  exact (min_le_right _ _).trans cost

#print axioms decode
#print axioms identify
#print axioms noisy_tests
end Bonus.Games
