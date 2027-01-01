import TensorFormBasis
import RadialTTClock

/-! # The parity-even spectral kernel on the closed right half-plane -/
noncomputable section
namespace ADM.Quantum.TensorForm
open TorusSpace Wheeler LatticeTT HJ.Sample Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

variable {z y : ℂ}

def symbol (z : ℂ) (k : ℝ) : ℂ := (k:ℂ)^3 / (1+k*z)

theorem denominator_re (hz : 0 ≤ z.re) {k : ℝ} (hk : 0 ≤ k) :
    1 ≤ (1+(k:ℂ)*z).re := by
  simpa [Complex.add_re,Complex.mul_re] using mul_nonneg hk hz

theorem denominator (hz : 0 ≤ z.re) {k : ℝ} (hk : 0 ≤ k) :
    1 ≤ ‖1+(k:ℂ)*z‖ := (denominator_re hz hk).trans (Complex.re_le_norm _)

theorem denominator_ne (hz : 0 ≤ z.re) {k : ℝ} (hk : 0 ≤ k) : 1+(k:ℂ)*z ≠ 0 :=
  norm_pos_iff.mp (one_pos.trans_le (denominator hz hk))

theorem symbol_pos (hz : 0 ≤ z.re) {k : ℝ} (hk : 0 < k) :
    0 < (symbol z k).re := by
  have h := one_pos.trans_le (denominator_re hz hk.le)
  have e := Complex.normSq_pos.mpr (denominator_ne hz hk.le)
  rw [symbol,← Complex.ofReal_pow,Complex.div_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,zero_div,add_zero]
  exact div_pos (mul_pos (by positivity) h) e

theorem symbol_bound (hz : 0 ≤ z.re) {k : ℝ} (hk : 0 ≤ k) :
    ‖symbol z k‖ ≤ k^3 := by
  rw [symbol,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hk]
  exact div_le_self (by positivity) (denominator hz hk)

theorem symbol_lip (hz : 0 ≤ z.re) (hy : 0 ≤ y.re) {k : ℝ} (hk : 0 ≤ k) :
    ‖symbol z k - symbol y k‖ ≤ ‖z-y‖ * k^4 := by
  have eq : symbol z k - symbol y k =
      (y-z)*(k:ℂ)^4 / ((1+(k:ℂ)*z)*(1+(k:ℂ)*y)) := by
    rw [symbol,symbol,div_sub_div _ _ (denominator_ne hz hk) (denominator_ne hy hk)]
    congr 1
    ring
  rw [eq,norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hk,norm_sub_rev y]
  exact div_le_self (by positivity)
    (one_le_mul_of_one_le_of_one_le (denominator hz hk) (denominator hy hk))

theorem subtract_local (hz : 0 ≤ z.re) (he : z ≠ 0) {k : ℝ} (hk : 0 ≤ k) :
    HJ.RadialTT.normal (HJ.RadialTT.profile k) z - (k:ℂ)^2 / z = -symbol z k := by
  have e := denominator_ne hz hk
  rw [HJ.RadialTT.response k he e,symbol]
  field_simp
  ring

#print axioms symbol_pos
#print axioms symbol_lip
#print axioms subtract_local

end ADM.Quantum.TensorForm
