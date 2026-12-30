import TorusGravitonEdgeFlowBase

/-! # Real Hamilton equations for the transfer from any initial time

First undo the scale and shear at the initial time. Rotate the resulting
oscillator data through the signed angle, then restore the scale and shear
at the final time.
-/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open Real (exp sin cos)
set_option maxHeartbeats 1200000

variable {k : ℝ}

private def rotH (k x q p t : ℝ) :=
  (exp x * q + p / k) * cos (angle k x t) + (exp (-x) * p) * sin (angle k x t)

private def rotP (k x q p t : ℝ) :=
  (exp (-x) * p) * cos (angle k x t) - (exp x * q + p / k) * sin (angle k x t)

private theorem position_eq (k x t q p : ℝ) :
    aa k x t * q + bb k x t * p = exp (-t) * rotH k x q p t - rotP k x q p t / k := by
  simp only [aa, bb, rotH, rotP, Real.exp_sub, Real.exp_neg]
  ring

private theorem momentum_eq (k x t q p : ℝ) :
    cc k x t * q + dd k x t * p = exp t * rotP k x q p t := by
  simp only [cc, dd, rotP, Real.exp_sub, Real.exp_add, Real.exp_neg]
  ring

private theorem angle_deriv (k x t : ℝ) :
    HasDerivAt (angle k x) (k * exp (-t)) t := by
  refine ((((hasDerivAt_id' t).neg.exp).const_sub (exp (-x))).const_mul k).congr_deriv ?_
  simp

private theorem rotH_deriv (k x t q p : ℝ) :
    HasDerivAt (rotH k x q p) (k * exp (-t) * rotP k x q p t) t := by
  have h := angle_deriv k x t
  refine ((h.cos.const_mul (exp x * q + p / k)).add
    (h.sin.const_mul (exp (-x) * p))).congr_deriv ?_
  unfold rotP
  ring

private theorem rotP_deriv (k x t q p : ℝ) :
    HasDerivAt (rotP k x q p) (-k * exp (-t) * rotH k x q p t) t := by
  have h := angle_deriv k x t
  refine ((h.cos.const_mul (exp (-x) * p)).sub
    (h.sin.const_mul (exp x * q + p / k))).congr_deriv ?_
  unfold rotH
  ring

theorem position_deriv (hk : k ≠ 0) (x t q p : ℝ) :
    HasDerivAt (fun u => aa k x u * q + bb k x u * p)
      (k * exp (-3*t) * (cc k x t * q + dd k x t * p)) t := by
  simp_rw [position_eq, momentum_eq]
  refine ((((hasDerivAt_id' t).neg.exp).mul (rotH_deriv k x t q p)).sub
    ((rotP_deriv k x t q p).div_const k)).congr_deriv ?_
  simp only [Pi.neg_apply]
  have hs : exp (-3*t) * exp t = exp (-t) * exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  calc
    _ = k * (exp (-t) * exp (-t)) * rotP k x q p t := by
      field_simp
      ring
    _ = _ := by rw [← hs]; ring

theorem momentum_deriv (hk : k ≠ 0) (x t q p : ℝ) :
    HasDerivAt (fun u => cc k x u * q + dd k x u * p)
      (-k * exp t * (aa k x t * q + bb k x t * p)) t := by
  simp_rw [momentum_eq, position_eq]
  refine ((Real.hasDerivAt_exp t).mul (rotP_deriv k x t q p)).congr_deriv ?_
  field_simp
  ring

#print axioms position_deriv
#print axioms momentum_deriv

end ADM.Quantum.Osgood.Pair.Edge
