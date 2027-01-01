import LapsePairSpatial

/-! # Only a first moment of the spatial variation is needed -/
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
variable {D : Ω → R →ₗ[ℝ] ℝ} {β : ℝ}
open JetWard.Regulated (jet_bound jet)
theorem Spatial.order_zero {B : Ω → ℝ} (hs : Spatial u l m A D β) (h : One.Readout u A)
    (hd : MeasureBound D B) (hi : Integrable (fun z => B z * ρ u.ψ.val z) μ) :
    OrderZero u l m := by
  intro b hb
  let C := ∫ z, B z * ρ u.ψ.val z ∂μ
  refine ⟨|β/2| * ((2*b^2) * |C|),by positivity,fun p q hp hq => ?_⟩
  obtain ⟨hj,heq⟩ := hs p q
  rw [heq,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_integral_le_integral_abs).trans ?_
  suffices hh : (∫ z, |wedge (A z) (D z) p q * ρ u.ψ.val z| ∂μ) ≤
      ∫ z, (2*b^2) * (B z * ρ u.ψ.val z) ∂μ by
    rw [integral_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_abs_self C) (by positivity))
  refine integral_mono hj.abs (hi.const_mul (2*b^2)) (fun z => ?_)
  rw [abs_mul, abs_of_nonneg (by exact sq_nonneg _ : 0 ≤ ρ u.ψ.val z),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (measure_wedge h hd hb hp hq z) (sq_nonneg _)
#print axioms Spatial.order_zero

end ADM.LapseShell.Dual
