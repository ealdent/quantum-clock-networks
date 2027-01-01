import LapseOneNormal

/-! # Angular summability for all state and generator readings -/
noncomputable section
namespace ADM.LapseShell.Dual
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real
set_option maxRecDepth 3500
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A : Ω → R →ₗ[ℝ] ℝ}
  {l m : R} (P : Patch l m)
/-- Sum the angular Bessel estimates against any vector in the
configuration representation, including either normal output. -/
theorem mass (h : One.Readout u A) (x : Torus.State μ F) (T : Finset ℕ) :
    ∑ n ∈ T, (‖u.F (P.C n) x‖^2 + ‖u.F (P.S n) x‖^2) ≤ P.K * ‖x‖^2 := by
  let f (n : ℕ) (z : Ω) := P.powerAt (A z) n * ρ x z
  have he (n) : f n =ᵐ[μ] fun z => ρ (u.F (P.C n) x) z + ρ (u.F (P.S n) x) z := by
    filter_upwards [rho_weight (h.action (P.C n) x),rho_weight (h.action (P.S n) x)]
      with z hz hy
    simp only [f,Patch.powerAt,hz,hy,add_mul]
  have hi (n) : Integrable (f n) μ := ((rho_int _).add (rho_int _)).congr (he n).symm
  have hf (n) : (∫ z, f n z ∂μ) = ‖u.F (P.C n) x‖^2 + ‖u.F (P.S n) x‖^2 := by
    rw [integral_congr_ae (he n),integral_add (rho_int _) (rho_int _),rho_norm,rho_norm]
  simp_rw [← hf]
  rw [← integral_finset_sum T (f:=f) (fun n _ => hi n),← rho_norm,← integral_const_mul]
  refine integral_mono (integrable_finset_sum _ (fun n _ => hi n)) ((rho_int x).const_mul _) ?_
  intro z
  change ∑ n ∈ T, P.powerAt (A z) n * ρ x z ≤ _
  rw [← Finset.sum_mul]
  have hb (p) : (A z p)^2 ≤ (1:ℝ)^2 * avg (p*p) := by simpa using h.cs z p
  have hh : ∑ n ∈ T, P.powerAt (A z) n ≤ P.K := by simpa using P.budget _ hb T
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
#print axioms mass

end ADM.LapseShell.Dual
