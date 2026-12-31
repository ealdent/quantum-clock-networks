import LapseFirstIntegral

/-! # The order-one spatial law bounds the averaged harmonic flux -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A D : Ω → R →ₗ[ℝ] ℝ}
  {d : Cap.Density Ω} {κ β : ℝ}
  {l m : R} (P : Patch l m)

/-- A first-order distributional response on one state. The bound may be
random and can fail off the support of the chosen state. -/
def OrderOne (x : Torus.State μ F) (D : Ω → R →ₗ[ℝ] ℝ) : Prop :=
  ∃ B : Ω → ℝ, Integrable B μ ∧
    ∀ᵐ z ∂μ, ∀ (p : R) (C : ℝ), 0 ≤ C → FirstTest p C → |D z p * ρ x z| ≤ C * B z

theorem distribution_bound (hd : OrderOne u.ψ.val D)
    (he : Edges (squared P) u (One.field d) D β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, |paired ((squared P).probes u) N| ≤ N*C := by
  obtain ⟨B,hB,h⟩ := hd
  obtain ⟨c,hc,hc'⟩ := all_bounds P
  refine ⟨|β/2| * (c*|∫ z, B z ∂μ|),by positivity,fun N => ?_⟩
  let f z := D z (aggregate (squared P) (One.field d z) N) * ρ u.ψ.val z
  obtain ⟨hi,hv⟩ := integrated (squared P) he N
  have h₀ : |∫ z, f z ∂μ| ≤ (N*c)*|∫ z, B z ∂μ| := by
    apply abs_integral_le_integral_abs.trans
    have hb : (∫ z, |f z| ∂μ) ≤ ∫ z, (N*c)*B z ∂μ := by
      apply integral_mono_ae hi.abs (hB.const_mul _)
      filter_upwards [h] with z hz
      exact hz _ _ (by positivity : 0 ≤ N*c) (hc' (Cap.cap d z) N)
    rw [integral_const_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  rw [hv,abs_mul]
  exact (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)).trans_eq (by ring)

#print axioms distribution_bound

end ADM.LapseShell.First
