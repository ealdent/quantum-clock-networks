import TorusHelixLaunch

/-! # A translation-invariant strain observable and its signed Fourier component -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {A B : Tensor R} {x y : R}

open Homogeneous (scaleSquared scale_exact)
open LatticeChart (shifted shifted_delta avg_pair_shift)
open LatticeLift (pair_rate)

/-- Squared difference between the eigenvalues of the transverse block. -/
def gap (q : Tensor R) : R :=
  (q 1 1 - q 2 2)^2 + (q 1 2 + q 2 1)^2

/-- No time, scale parameter or auxiliary momentum enters the readout. -/
def contrast (q : Tensor R) : ℝ := avg (gap q) / (4 * (scaleSquared q)^2)

/-- The signed coefficient uses a particular spatial phase. -/
def component (q : Tensor R) : ℝ := avg (pair (screw 0 0 1) q) / 2

theorem gap_screw (h a b : ℝ) : gap (screw h a b) = constField (4*b^2) := by
  apply eval_ext; intro p
  simp [gap,screw]
  linear_combination 4*b^2 * Real.sin_sq_add_cos_sq (p 0)

theorem contrast_shift (v : Point) (q : Tensor R) : contrast (shifted v q) = contrast q := by
  have he : gap (shifted v q) = TorusSpace.translate v (gap q) := by
    simp only [gap,shifted,pow_two,translate_add,translate_sub,translate_mul]
  have hδ := avg_pair_shift v delta q
  rw [shifted_delta] at hδ
  rw [contrast,contrast,he,avg_translate,scaleSquared,scaleSquared,hδ]

theorem contrast_scale (q : Tensor R) {a : ℝ} (ha : a ≠ 0) :
    contrast (a • q) = contrast q := by
  have he : gap (a • q) = a^2 • gap q := by
    apply eval_ext; intro p
    simp only [gap,Pi.smul_apply,map_pow,map_add,map_sub,map_smul,smul_eq_mul]
    ring
  rw [contrast,contrast,he,map_smul,scaleSquared,scaleSquared,pair_rate,map_smul,smul_eq_mul,
    smul_eq_mul,mul_div_assoc a _ 3,mul_pow,← mul_assoc,mul_comm (4:ℝ),mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero _ ha)]

variable {y : Params}

theorem metric_eq (hd : Ball s u.t (lift y)) :
    u.q (lift y) = screw (Real.exp (2*y.1)*(1-2*y.2.1.1))
      (Real.exp (2*y.1)*(1+y.2.1.1)) (Real.exp (2*y.1)*amplitude y) := metric hd

theorem contrast_eq (hd : Ball s u.t (lift y)) : contrast (u.q (lift y)) = amplitude y ^ 2 := by
  rw [contrast,scale_exact hd,metric_eq hd,gap_screw,mean_const]
  change 4*(Real.exp (2*y.1)*amplitude y)^2 / (4*(Real.exp (2*y.1))^2) = _
  field_simp

theorem component_eq (hd : Ball s u.t (lift y)) :
    component (u.q (lift y)) = Real.exp (2*y.1)*amplitude y := by
  rw [component,metric_eq hd,screw_pair,mean_const]
  ring

/-- A direct comparison at opposite ends of a half-period. -/
theorem varying (hd : Ball s u.t (lift y)) (ha : amplitude y ≠ 0) :
    eval 0 (u.q (lift y) 1 1) ≠ eval (Real.pi • axis 0) (u.q (lift y) 1 1) := by
  rw [metric_eq hd]
  simp [screw,axis]
  intro he
  exact (mul_ne_zero (Real.exp_pos (2*y.1)).ne' ha) (by linarith only [he])

#print axioms contrast_shift
#print axioms contrast_scale
#print axioms contrast_eq
#print axioms component_eq
#print axioms varying

end ADM.Quantum.TorusAtlas.Helix
