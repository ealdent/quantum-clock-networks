import Formal.ClockInterveneEvidenceSample
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! An explicit separation of all rival phases. Two distinct settings with a common difference rotate the selected entry by a nontrivial root of unity. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Evidence
open scoped Classical
open Internal Filter
variable {A B L X : Type} {m n : ℕ}
theorem sine {x m : ℝ} (l : 1 ≤ x) (b : x + 1 ≤ m) :
    2 / m ≤ Real.sin (Real.pi * x / m) := by
  have h : 0 < m := by linarith
  have p := Real.pi_pos
  have t (y : ℝ) (v : 1 ≤ y) (g : 2*y ≤ m) :
      2 / m ≤ Real.sin (Real.pi * y / m) := by
    have w : 0 < y := by linarith
    apply le_trans _ (Real.mul_le_sin (by positivity) ((div_le_iff₀ h).mpr ?_))
    · field_simp
      linarith
    nlinarith [mul_le_mul_of_nonneg_left g p.le]
  rcases le_total (2*x) m with f|f
  · exact t x l f
  rw [← Real.sin_pi_sub,show Real.pi - Real.pi*x/m = Real.pi*(m-x)/m by field_simp]
  exact t _ (by linarith) (by linarith)

theorem unit_norm (e : ℝ) : ‖Pulse.wave e‖ = 1 := by
  rw [Pulse.wave,mul_right_comm]
  simpa using norm_exp_ofReal_mul_I (Real.pi/2 * e)

theorem chord {x m : ℝ} (l : 1 ≤ x) (b : x + 1 ≤ m) :
    4 / m ≤ ‖Pulse.wave (4*x/m)-1‖ := by
  let z := Pulse.wave (2*x/m)
  have w : z.im = Real.sin (Real.pi*x/m) := by
    unfold z Pulse.wave
    rw [show (Real.pi/2:ℂ) * Complex.I * ↑(2*x/m:ℝ) =
      ↑(Real.pi*x/m:ℝ) * Complex.I by push_cast; ring,exp_ofReal_mul_I_im]
  have h : Pulse.wave (4*x/m)-1 = z*(z-conj z) := by
    rw [mul_sub,show z*z = Pulse.wave (4*x/m) by
      unfold z; rw [← Pulse.wave_add]; congr 1; ring]
    rw [show z*conj z = 1 from Pulse.wave_unit _]
  rw [h,norm_mul,show ‖z‖ = 1 from unit_norm _,one_mul]
  have g := Complex.abs_im_le_norm (z-conj z)
  rw [sub_im,conj_im,w] at g
  rw [show 4/m = 2*(2/m) by ring]
  linarith [sine l b,le_abs_self (Real.sin (Real.pi*x/m) - -Real.sin (Real.pi*x/m))]

theorem ahead {Δ : ℝ} (h : Δ ≠ 0) {q w : Question m} (e : w.1.val < q.1.val) :
    4 / (m:ℝ) ≤ ‖Pulse.wave (amount (step m Δ) q w * Δ)-1‖ := by
  have n : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt q.1.isLt
  have k : (w.1.val:ℝ)+1 ≤ q.1.val := by exact_mod_cast e
  have a : (q.1.val:ℝ)+1 ≤ m := by exact_mod_cast q.1.isLt
  rw [show amount (step m Δ) q w * Δ = 4 * ((q.1.val : ℝ)-w.1.val)/m by
    unfold amount step; field_simp]
  exact chord (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) w.1.val])
end Evidence
end Decision

end ClockNetwork.Intervene.Visibility
