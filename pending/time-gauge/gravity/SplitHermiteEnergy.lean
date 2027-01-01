import SplitHermiteBase

/-! # Two consecutive Hermite values cannot both be too small -/
noncomputable section
namespace ADM.Split.Hermite
open Finset
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

/-- A correction for nonreal spectral parameters, zero on the real axis. -/
def defect (z a b : ℂ) : ℝ := (z * a * conj b).re - (z * b * conj a).re

def energy (z a b : ℂ) (r : ℝ) : ℝ :=
  r * ‖a‖^2 + ‖b‖^2 - (z * a * conj b).re

theorem defect_step (z a b : ℂ) (r : ℝ) :
    defect z b (z * b - r * a) = 2 * z.im^2 * ‖b‖^2 + r * defect z a b := by
  simp only [defect,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem energy_step (z a b : ℂ) (r V : ℝ) :
    energy z b (z * b - r * a) (r+V) =
      r * energy z a b r + V * ‖b‖^2 + r * defect z a b := by
  simp only [energy,defect,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem recurrence (z : ℂ) (V : ℝ) (k : ℕ) :
    P z V (k+2) = z * P z V (k+1) - ((((k:ℝ)+1)*V : ℝ) : ℂ) * P z V k := by
  rw [P,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]

/-- The real-axis estimate persists for nonreal z because the defect is
nonnegative at every step of the recurrence. -/
theorem energy_lower (z : ℂ) {V : ℝ} (hV : 0 < V) (k : ℕ) :
    0 ≤ defect z (P z V k) (P z V (k+1)) ∧
    V * weight V k ≤ energy z (P z V k) (P z V (k+1)) (((k:ℝ)+1)*V) := by
  induction k with
  | zero =>
    have h₀ : defect z 1 z = 2 * z.im^2 := by
      simp only [defect,Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im,
        Complex.conj_re,Complex.conj_im]
      ring
    have h₁ : energy z 1 z V = V := by
      simp only [energy,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
        Complex.one_re,Complex.one_im,Complex.conj_re,Complex.conj_im]
      ring
    simp only [P,weight,Nat.factorial_zero,Nat.cast_zero,Nat.cast_one,pow_zero,zero_add,
      one_mul,mul_one,h₀,h₁,le_refl,and_true]
    positivity
  | succ k ih =>
    let r := ((k:ℝ)+1)*V
    have hr : 0 < r := by unfold r; positivity
    have he : (((k+1:ℕ):ℝ)+1)*V = r+V := by unfold r; push_cast; ring
    rw [recurrence z V k,he,defect_step,energy_step,weight_succ]
    constructor
    · exact add_nonneg (by positivity) (mul_nonneg hr.le ih.1)
    calc
      _ = r * (V * weight V k) := by unfold r; ring
      _ ≤ r * energy z (P z V k) (P z V (k+1)) r := mul_le_mul_of_nonneg_left ih.2 hr.le
      _ ≤ _ := le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
        (mul_nonneg hr.le ih.1)

theorem energy_upper (z a b : ℂ) (r : ℝ) :
    energy z a b r ≤ (r + ‖z‖^2) * ‖a‖^2 + 2 * ‖b‖^2 := by
  have h : -(z * a * conj b).re ≤ ‖z‖ * ‖a‖ * ‖b‖ := by
    simpa only [norm_mul,Complex.norm_conj] using
      (neg_le_abs (z * a * conj b).re).trans (Complex.abs_re_le_norm _)
  unfold energy
  nlinarith [sq_nonneg (‖z‖ * ‖a‖ - ‖b‖),mul_nonneg (mul_nonneg (norm_nonneg z)
    (norm_nonneg a)) (norm_nonneg b)]

#print axioms defect_step
#print axioms energy_step
#print axioms recurrence
#print axioms energy_lower
#print axioms energy_upper
end ADM.Split.Hermite
