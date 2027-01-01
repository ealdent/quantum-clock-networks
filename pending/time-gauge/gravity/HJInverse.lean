import HJRiccatiBoundary

/-! # Recovering the cubic boundary parameter at a positive argument

The profile is a fractional linear transformation whose determinant
is z³. Its inverse exists on both open half-planes. A nonreal target
also rules out the default value of division by zero.
-/
noncomputable section
namespace ADM.Quantum.HJ.Riccati
open Filter Set
open scoped Topology Real
set_option maxHeartbeats 620000

def inverseDen (z : ℝ) (w : ℂ) : ℂ :=
  ((z^2 * Real.sin z : ℝ) : ℂ) - w * ((Real.sin z - z * Real.cos z : ℝ) : ℂ)

def inverseData (z : ℝ) (w : ℂ) : ℂ :=
  (w * ((Real.cos z + z * Real.sin z : ℝ) : ℂ) - ((z^2 * Real.cos z : ℝ) : ℂ)) /
    inverseDen z w

variable {z : ℝ} {d w : ℂ}

theorem inverseDen_ne (hz : 0 < z) (hw : w.im ≠ 0) : inverseDen z w ≠ 0 := by
  intro h
  have e := congrArg Complex.im h
  simp only [inverseDen, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.zero_im, mul_zero, zero_add, zero_sub, neg_eq_zero] at e
  have hg := (mul_eq_zero.mp e).resolve_left hw
  rw [inverseDen, hg, Complex.ofReal_zero, mul_zero, sub_zero, Complex.ofReal_eq_zero] at h
  have hs := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hz.ne')
  rw [hs, zero_sub, neg_eq_zero] at hg
  have hc := (mul_eq_zero.mp hg).resolve_left hz.ne'
  have hc' := Real.sin_sq_add_cos_sq z
  rw [hs, hc] at hc'
  norm_num at hc'

private theorem residual_iff (hz : 0 < z) (hw : w.im ≠ 0) :
    residual (fun _ => w) d z = 0 ↔ d = inverseData z w := by
  conv_rhs => rw [inverseData, eq_div_iff (inverseDen_ne hz hw), eq_comm, ← sub_eq_zero]
  rw [residual, u_formula]
  apply iff_of_eq
  congr 1
  simp only [inverseDen, A, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_pow]
  ring

theorem y_inverse (hz : 0 < z) (hw : w.im ≠ 0) : y (inverseData z w) z = w := by
  have h := (residual_iff hz hw (d := inverseData z w)).mpr rfl
  exact (residual_zero hz.ne' h).2.2.symm

theorem y_eq_iff (hz : 0 < z) (hw : w.im ≠ 0) :
    y d z = w ↔ d = inverseData z w := by
  constructor
  · intro e
    have hu : u d z ≠ 0 := by
      intro h
      rw [← e, y, h, div_zero, Complex.zero_im] at hw
      exact hw rfl
    apply (residual_iff hz hw).mp
    exact sub_eq_zero.mpr ((eq_div_iff hu).mp e.symm)
  · intro e
    rw [e, y_inverse hz hw]

theorem y_sign (hz : 0 < z) (s : ℝ) (d : ℂ) :
    0 < s * (y d z).im ↔ 0 < s * d.im := by
  rw [imag_y]
  by_cases h : d.im = 0
  · simp [h]
  have hp : 0 < z^3 / Complex.normSq (u d z) :=
    div_pos (pow_pos hz 3) (Complex.normSq_pos.mpr (nonreal_ne d z h))
  rw [show s * (z^3 * d.im / Complex.normSq (u d z)) =
      s * d.im * (z^3 / Complex.normSq (u d z)) by ring]
  exact mul_pos_iff_of_pos_right hp

theorem inverse_sign (hz : 0 < z) (hw : w.im ≠ 0) (s : ℝ) :
    0 < s * (inverseData z w).im ↔ 0 < s * w.im := by
  rw [← y_sign hz s (inverseData z w), y_inverse hz hw]

theorem inverse_y (hz : 0 < z) (hd : d.im ≠ 0) : inverseData z (y d z) = d := by
  have hw : (y d z).im ≠ 0 := by
    rw [imag_y]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 3 hz.ne') hd)
      (Complex.normSq_pos.mpr (nonreal_ne d z hd)).ne'
  exact ((y_eq_iff hz hw).mp rfl).symm

/-- s = 1 gives the upper half-plane, s = -1 the lower. -/
theorem halfPlane_bijective (hz : 0 < z) (s : ℝ) :
    Set.BijOn (fun d => y d z) {d : ℂ | 0 < s * d.im} {w : ℂ | 0 < s * w.im} := by
  refine ⟨fun d h => (y_sign hz s d).mpr h, ?_, ?_⟩
  · intro d hd e he eq
    have hd' := right_ne_zero_of_mul (ne_of_gt (show 0 < s * d.im from hd))
    have he' := right_ne_zero_of_mul (ne_of_gt (show 0 < s * e.im from he))
    exact (inverse_y hz hd').symm.trans ((congrArg (inverseData z) eq).trans (inverse_y hz he'))
  · intro w hw
    have hw' := right_ne_zero_of_mul (ne_of_gt (show 0 < s * w.im from hw))
    exact ⟨inverseData z w, (inverse_sign hz hw' s).mpr hw, y_inverse hz hw'⟩

#print axioms inverseDen_ne
#print axioms y_inverse
#print axioms y_eq_iff
#print axioms inverse_y
#print axioms inverse_sign
#print axioms halfPlane_bijective
end ADM.Quantum.HJ.Riccati
