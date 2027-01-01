import GowdyVolumeUVVolumeUnique

/-! # One calibrated geometric reading in addition to the forward field statistics -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.GeometryTest
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History (Kin shift shift_ae)
open ArealFourier (fourier tensor tensor_norm tensor_ae)
open ArealWindow (law)
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Weyl (vacuum prefactor)
open Product (Op)

open Rigidity (Forecast)
open History (Dynamics)
variable {D E : Dynamics State} {τ : ℝ → ℝ} {a b : ℝ}

theorem accept_phase {z : ℂ} (hz : ‖z‖ = 1) (x : State) :
    accept (z • x) = accept x := by
  rw [accept_eq,accept_eq]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [map_smul,inner_smul_right,inner_smul_left,← mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one,one_mul]

/-- Under the forward field statistics, a single bounded volume effect on
one specified normalized input decides projective agreement on that interval. -/
theorem calibrated_iff (hu : Propagates D.U) (ht : Continuous τ) (hf : Forecast D.U E.U τ)
    (a b : ℝ) : τ = id ∧ (accept (E.U a b (prepare D a b)) = accept packet ↔
      Projective D E a b) := by
  obtain ⟨hid,hl⟩ := (Rigidity.forecast_iff hu ht).mp hf
  have hv := (propagates_iff E.U).mpr hl
  refine ⟨hid,volume_unique hu hv,?_⟩
  rintro ⟨z,hz,he⟩
  rw [he,prepare_ref,accept_phase hz]

theorem accept_range (x : State) (hx : ‖x‖ = 1) : accept x ∈ Icc (0:ℝ) 1 := by
  let μ := law (fourier x)
  have hm : ‖fourier x‖ = 1 := ((fourier (E := Radiation)).norm_map _).trans hx
  haveI : IsProbabilityMeasure μ := ArealWindow.law_probability hm
  refine ⟨integral_nonneg (fun _ => (Real.exp_pos _).le),?_⟩
  calc
    _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall (fun _ => (Real.exp_pos _).le)
      · exact integrable_const 1
      · exact Eventually.of_forall (fun q => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg q)))
    _ = 1 := by simp

#print axioms accept_phase
#print axioms calibrated_iff
#print axioms accept_range

end ADM.Gowdy.VolumeUV.GeometryTest
