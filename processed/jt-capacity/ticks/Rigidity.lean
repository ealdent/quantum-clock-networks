import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
open Real
namespace ShortArc

theorem one_lt (x : ℝ) (hx : (3/2:ℝ)^3 < x) : 1 < log x := by
  have a := log_le_sub_one_of_pos (show 0 < ((3/2:ℝ)⁻¹) by norm_num)
  rw [log_inv] at a
  norm_num at a
  have b := log_lt_log (by norm_num) hx
  rw [log_pow] at b
  norm_num at b
  linarith

/-- Arithmetic for converting a midpoint test, mean radius and endpoint
    projection bound to a quadratic spectral deficit estimate. -/
theorem rigidity (L g D r d t : ℝ)
    (hl : 0 < L) (hg : 0 ≤ g) (hD : 0 ≤ D) (ht : 0 ≤ t) (hd : d ≤ L^2/4)
    (radius : (99/100)^2*L*r ≤ 2*D)
    (midpoint : (99/100)^2*L*g/4 ≤ D + (3*L/2)*r)
    (plane : (99/100)*t ≤ 4*g*r) : d*t ≤ 36*D^2 := by
  have a : L*g ≤ 17*D := by linarith
  have b : (99/100)*L^2*t ≤ L^2*(4*g*r) := by
    have := mul_le_mul_of_nonneg_left plane (sq_nonneg L)
    linarith
  have e := mul_le_mul_of_nonneg_left radius (mul_nonneg hl.le hg)
  have f := mul_le_mul_of_nonneg_right a hD
  have z : L^2*t ≤ 144*D^2 := by
    linarith only [e,f,b,sq_nonneg D]
  linarith [mul_le_mul_of_nonneg_right hd ht]

theorem cost (d t D : ℝ) (hd : 0 < d) (ht : 0 ≤ t)
    (small : t ≤ D) (quad : d*t ≤ 36*D^2) :
    t*(1+log (d/t)) ≤ D*(1+log 36) := by
  have h36 : 1 < log 36 := by
    exact one_lt _ (by norm_num)
  rcases eq_or_lt_of_le ht with h|h
  · rw [← h,zero_mul]
    exact mul_nonneg (ht.trans small) (by linarith)
  have hD := h.trans_le small
  have x : d/t ≤ 36*(D/t)^2 := by
    field_simp
    linarith
  have y := log_le_log (div_pos hd h) x
  rw [log_mul (by norm_num) (by positivity),log_pow] at y
  have w := log_le_sub_one_of_pos (div_pos hD h)
  have m := mul_le_mul_of_nonneg_left w h.le
  rw [mul_sub,mul_div_cancel₀ _ h.ne'] at m
  have u := mul_le_mul_of_nonneg_left y h.le
  norm_num at u
  nlinarith [mul_nonneg (sub_nonneg.mpr small)
    (sub_nonneg.mpr h36.le)]

theorem coefficient (d : ℝ) (hd : 0 < d) (size : d ≤ 1/1024) :
    1+log 36 + log 8 < log ((1-d)/d) := by
  rw [add_assoc, ← log_mul (by norm_num) (by norm_num)]
  have e : 1 + log (36*8) < log 1023 := by
    rw [← lt_sub_iff_add_lt,← log_div (by norm_num) (by norm_num)]
    exact one_lt _ (by norm_num)
  exact e.trans_le (log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith)))

/-- H is the spectral entropy and h the binary endpoint entropy.
    The premise is the cross-entropy bound for weights (1-d,d,t*r_j). -/
theorem strict (H h d t D : ℝ) (hd : 0 < d) (size : d ≤ 1/1024)
    (ht : 0 ≤ t) (hD : 0 < D) (small : t ≤ D) (quad : d*t ≤ 36*D^2)
    (cross : H ≤ h - D*log ((1-d)/d) + t*log (d/t) + D*log 8 + log (1+t)) :
    H < h := by
  have a := cost d t D hd ht small quad
  have b := mul_lt_mul_of_pos_left (coefficient d hd size) hD
  have c := log_le_sub_one_of_pos (show 0 < 1+t by linarith)
  linarith

#print axioms rigidity
#print axioms cost
#print axioms coefficient
#print axioms strict
end ShortArc
#print axioms ShortArc.one_lt
