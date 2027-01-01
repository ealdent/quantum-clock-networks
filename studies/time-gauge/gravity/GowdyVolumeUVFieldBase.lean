import GowdyVolumeUVPushField
import GowdyVolumeUVFlowBase
import GowdyVolumeUVScaleBase
import GowdyVolumeUVMeanLift

/-! # One dimensionless field test in the original Fourier coefficients -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
variable {b L U : ℝ}


open VolumeUVDirect (constLift constLift_ae constLift_mean)
variable {x y : State} {N n : ℕ}

/-- Multiplier of D/2 representing ν times the unscaled squared field. -/
def gain (n : ℕ) (b : ℝ) := 2 * ((n:ℝ)+1) / Scale.s (n+1) b ^ 2

theorem gain_eq (n : ℕ) (b : ℝ) : gain n b = 2 * Real.exp (-b) := by
  rw [gain,Scale.s_sq (Nat.succ_ne_zero _),Nat.cast_succ,Real.exp_neg]
  field_simp

theorem field_eq (n : ℕ) (b q r : ℝ) :
    gain n b / 2 * (Scale.qNew (n+1) b q ^ 2 + Scale.qNew (n+1) b r ^ 2) =
      ((n:ℝ)+1)*(q^2+r^2) := by
  have h := Scale.s_pos (n+1) b
  unfold gain Scale.qNew
  field_simp

def gate (b : ℝ) : Op Oscillator := push (2 * Real.exp (-b))

theorem gate_eq (n : ℕ) (b : ℝ) {U : ℝ → Op Oscillator} (h : PositionEvolution U) :
    U (gain n b) = gate b := by rw [h.eq_push,gain_eq,gate]

def point (b : ℝ) : ℂ := ⟪ground.val,gate b ground.val⟫_ℂ

theorem point_eq (b : ℝ) : point b = (1 - Complex.I * (Real.exp (-b):ℂ))⁻¹ := by
  change ⟪ket 0,push (2 * Real.exp (-b)) (ket 0)⟫_ℂ = _
  rw [push_overlap]
  push_cast
  congr 1
  ring

theorem response (b : ℝ) : (point b).re = 1 / (1 + Real.exp (-b)^2) := by
  rw [point_eq,Complex.inv_re,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im,sq,-Complex.ofReal_exp]

theorem response_strict : StrictMono (fun b => (point b).re) := by
  intro a b hab
  dsimp only
  rw [response,response]
  exact one_div_lt_one_div_of_lt (by positivity) (add_lt_add_left
    (pow_lt_pow_left₀ (Real.exp_lt_exp.mpr (neg_lt_neg hab)) (by positivity) (by decide : (2:ℕ) ≠ 0)) _)

#print axioms gain_eq
#print axioms field_eq
#print axioms gate_eq
#print axioms point_eq
#print axioms response
#print axioms response_strict

end ADM.Gowdy.VolumeUV.Field
