import ModularTime.GowRay

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
/-! Instantaneous oscillator coordinates on the reduced gravity wave. -/

def rate (h z : ℝ) := √(q h z)
def reference (h z : ℝ) := (rate h z)⁻¹
def correction (h z : ℝ) := h^3/(4*z^3*(rate h z)^3)
def slopeW (h z : ℝ) := -3*h^3/(4*z^4*(rate h z)^5)

theorem rate_one (h z : ℝ) : 1 ≤ rate h z :=
  Real.one_le_sqrt.mpr (by unfold q; linarith [sq_nonneg (h/z)])

theorem rate_pos (h z : ℝ) : 0 < rate h z := zero_lt_one.trans_le (rate_one _ _)

theorem rate_sq (h z : ℝ) : (rate h z)^2=q h z := Real.sq_sqrt (q_pos _ _).le

theorem rate_deriv (h : ℝ) {z : ℝ} (p : 0 < z) :
    HasDerivAt (rate h) (-h^2/(4*z^3*rate h z)) z := by
  convert (Real.hasDerivAt_sqrt (q_pos h z).ne').comp z (q_deriv h p) using 1
  change _ = 1/(2*rate h z)*_
  have y := rate_pos h z
  field_simp
  ring

theorem correction_deriv (h : ℝ) {z : ℝ} (p : 0 < z) :
    HasDerivAt (correction h) (slopeW h z) z := by
  have y := rate_pos h z
  have a : 0 < 4*z^3*(rate h z)^3 := by positivity
  convert (hasDerivAt_const z (h^3)).div
    ((((hasDerivAt_id' z).fun_pow 3).const_mul 4).mul
      ((rate_deriv h p).fun_pow 3)) a.ne' using 1
  have w : 4*z^2*rate h z^2 = 4*z^2+h^2 := by
    rw [rate_sq,q]
    field_simp
  norm_num [slopeW]
  field_simp
  ring_nf
  grind

theorem correction_bound {z m : ℝ} (hh : 0 < h) (hm : 0 < m) (hz : m ≤ z) :
    |correction h z| ≤ h^3/(4*m^3) ∧ |slopeW h z| ≤ 3*h^3/(4*m^4) := by
  have a := rate_pos h z
  have d := hm.trans_le hz
  have u (k l : ℕ) : 4*m^k ≤ 4*z^k*(rate h z)^l :=
    (show 4*m^k ≤ 4*z^k by gcongr).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (rate_one _ _)))
  unfold correction slopeW
  rw [abs_of_pos (by positivity : 0 < h^3/(4*z^3*(rate h z)^3)),neg_mul,neg_div,abs_neg,
    abs_of_pos (by positivity : 0 < 3*h^3/(4*z^4*(rate h z)^5))]
  exact ⟨div_le_div_of_nonneg_left (by positivity) (by positivity) (u 3 3),
    div_le_div_of_nonneg_left (by positivity) (by positivity) (u 4 5)⟩
end ModularTime.Gowdy

