import SliceFluxProbe

/-! # Two physical ports measure the signed quadrature on any initial state -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
open Tidal.Fock (Space)
variable {U : R}

def arm (b : Bool) : ℂ := if b then Complex.I else -Complex.I

/-- The two output maps of a coherent superposition of opposite pulse orders. -/
def port (h : Spacelike T) (k : Spacelike U) (F : Data) (i : Index)
    (r : ℝ) (b : Bool) : Space →L[ℂ] Space :=
  let A := pulse h (inverseAt T F) r
  let B := pulse k (wave U (flipIndex i)) (probeFactor i)⁻¹
  (1/2:ℝ) • (A * B - arm b • (B * A))

theorem fringe (θ : ℝ) (b : Bool) :
    ‖Complex.exp ((θ:ℂ) * Complex.I) - arm b‖ ^ 2 =
      2 - 2 * (if b then Real.sin θ else -Real.sin θ) := by
  cases b <;>
    simp only [arm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im,Bool.false_eq_true,↓reduceIte] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

theorem pulse_norm (h : Spacelike T) (F : Data) (r : ℝ) (x : Space) :
    ‖pulse h F r x‖ = ‖x‖ :=
  Tidal.Fock.Pulse.U_norm (creator_sum h F) (creator_zero T F) r x

theorem port_sq (h : Spacelike T) (k : Spacelike U) (F : Data) (i : Index) (r : ℝ)
    (b : Bool) (x : Space) :
    ‖port h k F i r b x‖ ^ 2 =
      (1 + (if b then 1 else -1) * Real.sin (2*r*avg (dot F (wave T i))))/2 * ‖x‖^2 := by
  unfold port
  dsimp only
  rw [quadrature_pulse,← _root_.sub_smul (Complex.exp _) (arm b)
    (pulse k (wave U (flipIndex i)) (probeFactor i)⁻¹ * pulse h (inverseAt T F) r)]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,norm_smul,
    pulse_norm,mul_pow,fringe,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  rw [neg_mul,neg_mul,Real.sin_neg]
  cases b <;> simp <;> ring
#print axioms fringe
#print axioms pulse_norm
#print axioms port_sq

end ADM.Slice.GraphFlux
