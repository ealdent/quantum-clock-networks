import GowdyUVContinuity
import GowdyUVStability

/-!
# Gowdy evolution and clock information on the infinite tower

The Hilbert-Schmidt test is evaluated directly on coordinate vectors.
The statistical conclusion uses an independent Gaussian ensemble per
harmonic, with the same preparation time s for both quadratures.
-/

noncomputable section
namespace ADM.Gowdy.UV
open MeasureTheory Filter ADM.Quantum.HJ
open scoped Topology
set_option maxHeartbeats 740000

def basisVector (n j : ℕ) : ℂ := if j = n then 1 else 0

def offDiagonal (M : ℝ → Step) (z : ℕ → ℂ) (n : ℕ) :=
  (M (freq n)).beta * star (z n)

/-- Sum over the orthogonal unit coordinate vectors of one real tower. -/
def HilbertSchmidtTest (M : ℝ → Step) : Prop :=
  Summable fun n => ∑' j, ‖offDiagonal M (basisVector n) j‖ ^ 2

theorem off_diagonal_component (M : ℝ → Step) (n : ℕ) :
    (∑' j, ‖offDiagonal M (basisVector n) j‖ ^ 2) = ‖(M (freq n)).beta‖ ^ 2 := by
  rw [tsum_eq_single n]
  · simp [offDiagonal,basisVector]
  · intro j hj
    simp [offDiagonal,basisVector,hj]

theorem coordinate_test (M : ℝ → Step) : HilbertSchmidtTest M ↔ Square M := by
  simp only [HilbertSchmidtTest,Square,off_diagonal_component]

theorem paired_test (M : ℝ → Step) :
    Summable (fun n => 2 * ‖(M (freq n)).beta‖ ^ 2) ↔ Square M := by
  constructor
  · intro h
    have e := h.div_const 2
    unfold Square
    exact e.congr fun n => by ring
  · intro h
    exact Summable.mul_left 2 h

variable {ρ s t r u : ℝ}

theorem canonical_test (hρ : 0 < ρ) (hs : 0 < s) (ht : 0 < t) :
    HilbertSchmidtTest (fun k => scaled k s t) ∧
      (HilbertSchmidtTest (fun k => raw ρ k s t) ↔ s = t) := by
  rw [coordinate_test,coordinate_test]
  exact ⟨scaled_square hs ht,raw_square_iff hρ hs ht⟩

/-- A fixed finite observation of both real harmonics cannot give
distinct almost sure labels, even when the readout is unrestricted. -/
theorem finite_pairs {α : Type*} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u)
    (F : Finset ℕ) (read : (↥F → ℝ) × (↥F → ℝ) → α) {a b : α}
    (h : ∀ᵐ z ∂(Sample.marginal (sigmaQ s t) F).prod (Sample.marginal (sigmaQ s t) F), read z = a)
    (g : ∀ᵐ z ∂(Sample.marginal (sigmaQ r u) F).prod (Sample.marginal (sigmaQ r u) F), read z = b) :
    a = b := by
  have e := Sample.marginal_ac (σ := sigmaQ s t) (τ := sigmaQ r u) F
    (fun n _ => iff_of_false (sigmaQ_pos hs ht n).ne' (sigmaQ_pos hr hu n).ne')
  obtain ⟨_,h₁,h₂⟩ := (h.and ((e.prod e).ae_le g)).exists
  exact h₁.symm.trans h₂

theorem observation_contrast (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u)
    (hne : t ≠ u) :
    radiusLaw s t ⟂ₘ radiusLaw r u ∧
    (∀ᵐ z ∂bothQ s t, pairReading z = t) ∧ (∀ᵐ z ∂bothQ r u, pairReading z = u) ∧
      ¬ ∃ read : Paired → ℝ, (∀ᵐ z ∂bothY s t, read z = t) ∧ (∀ᵐ z ∂bothY r u, read z = u) := by
  refine ⟨radius_singular hs ht hr hu hne,pair_recovered hs ht,pair_recovered hr hu,?_⟩
  rintro ⟨read,h,g⟩
  exact hne (no_pair_scaled_reading hs ht hr hu read h g)

#print axioms off_diagonal_component
#print axioms coordinate_test
#print axioms paired_test
#print axioms canonical_test
#print axioms finite_pairs
#print axioms observation_contrast

end ADM.Gowdy.UV
