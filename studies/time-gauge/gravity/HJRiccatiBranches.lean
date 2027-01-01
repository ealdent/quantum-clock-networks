import HJRiccati

/-! # Nonreal choices of the cubic coefficient

All nonreal boundary parameters avoid real poles. The sign of the
imaginary part is exactly the sign of the cubic data on z > 0.
-/
noncomputable section
namespace ADM.Quantum.HJ.Riccati
open Filter Set
open scoped Topology Real
set_option maxHeartbeats 550000

variable (d : ℂ) (z : ℝ)

private theorem area :
    ((z:ℂ)^2 * A d z).im * (u d z).re - ((z:ℂ)^2 * A d z).re * (u d z).im = z^3*d.im := by
  simp only [A, u_formula, ← Complex.ofReal_pow, Complex.mul_im, Complex.mul_re,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im]
  calc
    _ = z^3*d.im * (Real.sin z ^ 2 + Real.cos z ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem nonreal_ne (hd : d.im ≠ 0) : u d z ≠ 0 := by
  intro h
  by_cases hz : z = 0
  · rw [hz, u_zero] at h
    exact one_ne_zero h
  have e := area d z
  rw [h, Complex.zero_re, Complex.zero_im, mul_zero, mul_zero, sub_zero] at e
  exact mul_ne_zero (pow_ne_zero 3 hz) hd e.symm

theorem imag_y : (y d z).im = z^3*d.im / Complex.normSq (u d z) := by
  rw [y, Complex.div_im, ← sub_div, area]

theorem imag_pos (hz : 0 < z) (hd : 0 < d.im) : 0 < (y d z).im := by
  rw [imag_y]
  exact div_pos (mul_pos (pow_pos hz 3) hd)
    (Complex.normSq_pos.mpr (nonreal_ne d z hd.ne'))

theorem imag_neg (hz : 0 < z) (hd : d.im < 0) : (y d z).im < 0 := by
  rw [imag_y]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos hz 3) hd)
    (Complex.normSq_pos.mpr (nonreal_ne d z hd.ne))

private theorem rational_branch (h : d^2 = -1) (hn : d.im ≠ 0) :
    y d z = (z:ℂ)^2 / (1 - d*z) := by
  have e : u d z = (1-d*z)*A d z := by
    unfold u A B
    calc
      _ = (1-d*z)*(Real.cos z + d*Real.sin z) +
          (d^2+1) * z * Real.sin z := by ring
      _ = _ := by rw [h, neg_add_cancel, zero_mul, zero_mul, add_zero]
  have hu := nonreal_ne d z hn
  rw [e] at hu
  rw [y, e, div_eq_div_iff hu (left_ne_zero_of_mul hu)]
  ring

theorem plus : u Complex.I z ≠ 0 ∧
    y Complex.I z = (z:ℂ)^2 / (1 - Complex.I*z) :=
  ⟨nonreal_ne _ _ (by simp), rational_branch _ _ Complex.I_sq (by simp)⟩

theorem minus : u (-Complex.I) z ≠ 0 ∧
    y (-Complex.I) z = (z:ℂ)^2 / (1 + Complex.I*z) := by
  refine ⟨nonreal_ne _ _ (by simp), ?_⟩
  rw [rational_branch _ _ (by rw [neg_sq, Complex.I_sq]) (by simp), neg_mul, sub_neg_eq_add]

theorem sign_choices (hz : 0 < z) : 0 < (y Complex.I z).im ∧ (y (-Complex.I) z).im < 0 :=
  ⟨imag_pos _ _ hz (by simp), imag_neg _ _ hz (by simp)⟩

theorem reflection : y d (-z) = y (-d) z := by
  simp only [y, u, A, B, Real.sin_neg, Real.cos_neg, Complex.ofReal_neg, neg_sq,
    neg_mul, mul_neg, sub_neg_eq_add]
  ring

theorem even : y 0 (-z) = y 0 z := by rw [reflection, neg_zero]

theorem even_iff : (∀ᶠ x in 𝓝[≠] (0:ℝ), y d (-x) = y d x) ↔ d = 0 := by
  constructor
  · intro h
    have e : ∀ᶠ x in 𝓝[≠] (0:ℝ), cubic (y (-d)) x = cubic (y d) x := by
      filter_upwards [h] with x hx
      rw [cubic, cubic, ← reflection, hx]
    exact CharZero.neg_eq_self_iff.mp
      (tendsto_nhds_unique ((cubic_limit (-d)).congr' e) (cubic_limit d))
  · intro h
    rw [h]
    exact Eventually.of_forall even

#print axioms nonreal_ne
#print axioms imag_y
#print axioms plus
#print axioms minus
#print axioms sign_choices
#print axioms reflection
#print axioms even
#print axioms even_iff
end ADM.Quantum.HJ.Riccati
