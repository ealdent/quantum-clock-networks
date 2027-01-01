import GowdyVolumeGraphSigned

/-! # Positive control of the signed Hamiltonian along a lattice trajectory

Multiplying the Hamiltonian by the signed scale fixes the sign of the
quadratic part. A constant shift then controls the energy on either sheet.
-/
noncomputable section
namespace ADM.Gowdy.VolumeEnvelope
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp VolumeGraph
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {N : ℕ} [NeZero N] (A : VolumeGraph.Lattice N E)

def energy (t : ℝ) (x : E) : ℝ := (⟪x,C A t x⟫_ℂ).re

def work (k t : ℝ) := k • P A + C A t

def excess (k t : ℝ) (x : E) : ℝ :=
  (⟪x,work A k t x⟫_ℂ).re + k^2/2 * ‖x‖^2

theorem work_sa (k t : ℝ) : IsSelfAdjoint (work A k t) :=
  (IsSelfAdjoint.smul (show IsSelfAdjoint k from rfl) (P_sa A)).add (C_sa A t)

theorem work_eq {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    work A k t = k • ham (model A) k t := by
  change k • P A + C A t = k • (P A + k⁻¹ • C A t)
  rw [smul_add,smul_smul,mul_inv_cancel₀ hk,one_smul]

theorem excess_eq (k t : ℝ) (x : E) :
    excess A k t x = k * (⟪x,P A x⟫_ℂ).re + energy A t x + k^2/2 * ‖x‖^2 := by
  rw [excess,work,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    inner_add_right,← Complex.coe_smul,inner_smul_right,Complex.add_re,
    Complex.re_ofReal_mul,energy]

theorem comparison (k t : ℝ) (x : E) :
    energy A t x ≤ 2 * excess A k t x ∧
    2 * excess A k t x ≤ 3 * energy A t x + 2*k^2 * ‖x‖^2 := by
  have h := (Complex.abs_re_le_norm ⟪x,P A x⟫_ℂ).trans (norm_inner_le_norm x (P A x))
  have he := mul_le_mul_of_nonneg_left h (abs_nonneg k)
  rw [← abs_mul] at he
  have hz := sq_nonneg (|k| * ‖x‖ - ‖P A x‖)
  rw [sub_sq,mul_pow,sq_abs] at hz
  rw [excess_eq,energy]
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,hz,P_control A t x]

def moving := (2*Real.pi*spacing N) • ∑ i, movingPart A i

def stationary := (2*Real.pi*spacing N) • ∑ i, staticPart A i

theorem moving_pos (x : E) : 0 ≤ (⟪x,moving A x⟫_ℂ).re := by
  rw [moving,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
    Complex.re_ofReal_mul,ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum]
  refine mul_nonneg (mul_nonneg (by positivity) (spacing_pos N).le)
    (Finset.sum_nonneg fun i _ => ?_)
  rw [movingPart,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,
    square_inner,square_inner]
  positivity

theorem stationary_pos (x : E) : 0 ≤ (⟪x,stationary A x⟫_ℂ).re := by
  rw [stationary,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
    Complex.re_ofReal_mul,ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum]
  refine mul_nonneg (mul_nonneg (by positivity) (spacing_pos N).le)
    (Finset.sum_nonneg fun i _ => ?_)
  rw [staticPart,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,
    square_inner,square_inner]
  positivity

def production (t : ℝ) (x : E) : ℝ :=
  (⟪x,((2*Real.exp t^2) • moving A) x⟫_ℂ).re

theorem production_bounds (t : ℝ) (x : E) :
    0 ≤ production A t x ∧ production A t x ≤ 2 * energy A t x := by
  have he : C A t = stationary A + (Real.exp t)^2 • moving A := C_split A t
  rw [production,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
    Complex.re_ofReal_mul,energy,he,ContinuousLinearMap.add_apply,inner_add_right,
    Complex.add_re,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
    Complex.re_ofReal_mul]
  exact ⟨mul_nonneg (by positivity) (moving_pos A x),by linarith only [stationary_pos A x]⟩

theorem work_deriv (k t : ℝ) :
    HasDerivAt (work A k) ((2*Real.exp t^2) • moving A) t := by
  have he : HasDerivAt (fun r => Real.exp r ^ 2) (2*Real.exp t^2) t := by
    simpa only [sq,Pi.mul_def,← two_mul] using
      (Real.hasDerivAt_exp t).mul (Real.hasDerivAt_exp t)
  have h (r : ℝ) : work A k r =
      k • P A + (stationary A + (Real.exp r)^2 • moving A) := by
    rw [work,C_split]
    rfl
  rw [funext h]
  exact ((he.smul_const (moving A)).const_add (stationary A)).const_add (k • P A)

#print axioms energy
#print axioms work
#print axioms excess
#print axioms work_sa
#print axioms work_eq
#print axioms excess_eq
#print axioms comparison
#print axioms moving
#print axioms stationary
#print axioms moving_pos
#print axioms stationary_pos
#print axioms production
#print axioms production_bounds
#print axioms work_deriv

end ADM.Gowdy.VolumeEnvelope
