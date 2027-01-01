import HJRiccatiBoundary

/-! # Rotation of the cubic boundary data at each frequency

The real Möbius rotation is an auxiliary variable. It differs from
the normalized mode by a fractional linear correction of order 1/z
near finite limits. The estimates below are independent of the angle.
-/
noncomputable section
namespace ADM.Quantum.HJ.Riccati
open Filter Set
open scoped Topology Real
set_option maxHeartbeats 620000

def turn (d : ℂ) (z : ℝ) := -A d z / B d z

theorem B_nonreal (d : ℂ) (z : ℝ) (hd : d.im ≠ 0) : B d z ≠ 0 := by
  intro e
  have t := congrArg Complex.im e
  simp only [B, Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_add, sub_zero, Complex.zero_im] at t
  have hc := (mul_eq_zero.mp t).resolve_left hd
  have hs : Real.sin z = 0 := by
    simpa only [B, hc, Complex.ofReal_zero, mul_zero, zero_sub, neg_eq_zero,
      Complex.ofReal_eq_zero] using e
  have ht := Real.sin_sq_add_cos_sq z
  rw [hs, hc] at ht
  norm_num at ht

theorem roots {a : ℂ} : a^2 = -1 ↔ a = Complex.I ∨ a = -Complex.I := by
  rw [← Complex.I_sq, sq_eq_sq_iff_eq_or_eq_neg]

theorem roots_nonreal {a : ℂ} (ha : a^2 = -1) : a.im ≠ 0 := by
  rcases roots.mp ha with rfl | rfl <;> simp

private theorem B_unit {a : ℂ} (ha : a^2 = -1) (z : ℝ) : ‖B a z‖ = 1 := by
  have t : ‖B a z‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rcases roots.mp ha with rfl | rfl <;>
      simp only [B, Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re,
        Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.neg_re,
        Complex.neg_im] <;> nlinarith [Real.sin_sq_add_cos_sq z]
  nlinarith [norm_nonneg (B a z)]

theorem turn_norm {a : ℂ} (ha : a^2 = -1) (d : ℂ) (z : ℝ) (hb : B d z ≠ 0) :
    ‖turn d z - a‖ * ‖B d z‖ = ‖d - a‖ := by
  have e : (turn d z - a) * B d z = (d - a) * B (-a) z := by
    rw [sub_mul, turn, div_mul_cancel₀ _ hb]
    unfold A B
    calc
      _ = (d-a)*(-a*Real.cos z-Real.sin z) - (a^2+1)*Real.cos z := by ring
      _ = _ := by rw [ha, neg_add_cancel, zero_mul, sub_zero]
  rw [← norm_mul, e, norm_mul, B_unit (show (-a)^2 = -1 by rw [neg_sq, ha]), mul_one]

/-- The absolute reflection coefficient is independent of frequency.
The quotient is used for upper half-plane data, where its denominator
is nonzero. -/
theorem reflection_norm (d : ℂ) (z : ℝ) (hd : 0 < d.im) :
    ‖(turn d z - Complex.I) / (turn d z + Complex.I)‖ =
      ‖(d - Complex.I) / (d + Complex.I)‖ := by
  have hb := B_nonreal d z hd.ne'
  have hp := turn_norm Complex.I_sq d z hb
  have hm := turn_norm (a := -Complex.I) (by rw [neg_sq, Complex.I_sq]) d z hb
  rw [sub_neg_eq_add, sub_neg_eq_add] at hm
  rw [norm_div, norm_div, ← hp, ← hm, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hb)]

private theorem norm_change {a : ℂ} (ha : a^2 = -1) (d : ℂ) (z : ℝ) :
    ‖B d z‖ - 1 ≤ ‖d-a‖ ∧ 1 - ‖B d z‖ ≤ ‖d-a‖ := by
  have e : ‖B d z - B a z‖ ≤ ‖d-a‖ := by
    rw [B, B, sub_sub_sub_cancel_right, ← sub_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one z)
  have h := norm_sub_norm_le (B a z) (B d z)
  rw [norm_sub_rev] at h
  rw [← B_unit ha z]
  exact ⟨(norm_sub_norm_le _ _).trans e, h.trans e⟩

theorem turn_close {a : ℂ} (ha : a^2 = -1) (d : ℂ) (z : ℝ) (hb : B d z ≠ 0) :
    (‖d-a‖ ≤ 1/2 → ‖turn d z-a‖ ≤ 2*‖d-a‖) ∧
    (‖turn d z-a‖ ≤ 1/2 → ‖d-a‖ ≤ 2*‖turn d z-a‖) := by
  obtain ⟨h₁,h₂⟩ := norm_change ha d z
  have e := turn_norm ha d z hb
  constructor
  · intro h
    have ht : 1/2 ≤ ‖B d z‖ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left ht (norm_nonneg (turn d z - a))]
  · intro h
    have ht : ‖B d z‖ ≤ 1 + ‖d-a‖ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left ht (norm_nonneg (turn d z - a)),
      mul_le_mul_of_nonneg_right h (norm_nonneg (d-a))]

#print axioms B_nonreal
#print axioms turn_norm
#print axioms reflection_norm
#print axioms turn_close
end ADM.Quantum.HJ.Riccati
