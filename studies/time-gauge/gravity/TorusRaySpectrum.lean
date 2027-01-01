import TorusRaySpectrumPoints
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Full spectrum and maximal distance from a scalar phase -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Ray
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open TorusUnitary (Path)
attribute [local instance] TorusUnitary.Path.realE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [CompleteSpace E]

/-- Approximate eigenvectors supply one inclusion. The opposite inclusion
comes from the unitary of the norm-continuous propagator. -/
theorem spectrum_eq_circle (A : TorusUnitary.Path E) (κ r t : ℝ)
    (ha : ∀ z : ℂ, ‖z‖ = 1 → Approx (A.U κ r t) z) :
    spectrum ℂ (A.U κ r t) = Metric.sphere 0 1 := by
  have hu : A.U κ r t ∈ unitary (E →L[ℂ] E) := by
    rw [unitary.mem_iff,A.U_star,A.U_mul,A.U_mul,A.U_self,A.U_self]
    exact ⟨rfl,rfl⟩
  exact Subset.antisymm (spectrum.subset_circle_of_unitary hu)
    (fun z hz => (ha z (mem_sphere_zero_iff_norm.mp hz)).mem_spectrum)

theorem phase_distance (A : TorusUnitary.Path E) (κ r t : ℝ)
    (ha : ∀ z : ℂ, ‖z‖ = 1 → Approx (A.U κ r t) z) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖A.U κ r t - z • (1 : E →L[ℂ] E)‖ = 2 := by
  rw [Approx.distance (A.U_norm_le κ r t) ha z,hz]
  norm_num

/-- A continuous family sweeping through at least one turn suffices.
No analyticity, monotonicity or small-coupling assumption enters. -/
theorem circle_spectrum (A : TorusUnitary.Path E) (κ r t : ℝ)
    (f : ℝ → ℝ) (hf : Continuous f)
    (ha : ∀ θ, Approx (A.U κ r t) (Complex.exp (-Complex.I * (κ : ℂ) * (f θ : ℂ))))
    (h : 2 * Real.pi ≤ |κ| * |f Real.pi - f 0|) :
    spectrum ℂ (A.U κ r t) = Metric.sphere 0 1 ∧
      ∀ z : ℂ, ‖A.U κ r t - z • (1 : E →L[ℂ] E)‖ = 1 + ‖z‖ := by
  have hfull := circle f hf ha h
  exact ⟨spectrum_eq_circle A κ r t hfull, Approx.distance (A.U_norm_le κ r t) hfull⟩

#print axioms spectrum_eq_circle
#print axioms phase_distance
#print axioms circle_spectrum

end ADM.Quantum.AntiWick.Infinite.Ray
