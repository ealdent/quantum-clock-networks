import ModularTime.AreaPhasePair

/-! A finite geometric sum is the comparison polynomial for the
Poisson kernel. Its norm bound becomes exact on the centered grid. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Grid
open Real Finset MeasureTheory Set
set_option maxHeartbeats 1100000

def ray (r t : ℝ) : ℂ := (r:ℂ) * rotate (t+π)

def denom (r t : ℝ) := 1+2*r*cos t+r^2

def block (m : ℕ) (r t : ℝ) := ∑ j ∈ range m, ray r t ^ j

def cross (i j : ℕ) (r t : ℝ) :=
  (ray r t ^ i * starRingEnd ℂ (ray r t ^ j)).re

theorem rotate_nat (a : ℝ) (k : ℕ) : rotate a ^ k = rotate (k*a) := by
  rw [rotate,rotate,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem rotate_add (a b : ℝ) : rotate (a+b) = rotate a * rotate b := by
  rw [rotate,rotate,rotate,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem rotate_pi : rotate π = -1 := by
  apply Complex.ext
  · rw [rotate_re,cos_pi,Complex.neg_re,Complex.one_re]
  · rw [rotate,Complex.exp_ofReal_mul_I_im,sin_neg,sin_pi,Complex.neg_im,Complex.one_im]

theorem ray_norm {r : ℝ} (h : 0 ≤ r) (t : ℝ) : ‖ray r t‖ = r := by
  rw [ray,norm_mul,Complex.norm_real,norm_eq_abs,abs_of_nonneg h,rotate_norm,mul_one]

theorem ray_pow (r t : ℝ) (k : ℕ) :
    ray r t ^ k = ↑(r^k) * rotate (k*(t+π)) := by
  rw [ray,mul_pow,rotate_nat,Complex.ofReal_pow]

theorem ray_distance (r t : ℝ) : ‖ray r t-1‖^2 = denom r t := by
  rw [ray,norm_sub_rev,← Complex.ofReal_one,rotate_gap,cos_add_pi,denom]
  ring

theorem denom_lower {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (1-r)^2 ≤ denom r t := by
  unfold denom
  nlinarith only [mul_le_mul_of_nonneg_left (neg_one_le_cos t) hr]

theorem denom_pos {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) (t : ℝ) :
    0 < denom r t :=
  lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hr.2)) (denom_lower hr.1 t)

theorem block_identity (m : ℕ) (r t : ℝ) :
    ‖block m r t‖^2 * denom r t = ‖ray r t ^ m - 1‖^2 := by
  rw [← ray_distance,← mul_pow,← norm_mul,block,geom_sum_mul]

theorem block_le (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖block m r t‖^2 * denom r t ≤ (1+r^m)^2 := by
  rw [block_identity]
  have h := norm_sub_le (ray r t ^ m) 1
  rw [norm_pow,ray_norm hr,norm_one,add_comm] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h _

theorem block_square (m : ℕ) (r t : ℝ) :
    ‖block m r t‖^2 = ∑ i ∈ range m, ∑ j ∈ range m, cross i j r t := by
  rw [Complex.sq_norm,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj]
  simp only [block,map_sum,Finset.sum_mul,Finset.mul_sum,Complex.re_sum,cross]
  rw [sum_comm]

theorem cross_symm (i j : ℕ) (r t : ℝ) : cross i j r t = cross j i r t := by
  simp only [cross,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem cross_eval {i j : ℕ} (h : j ≤ i) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    cross i j r t = (r^j)^2*r^(i-j)*cos ((i-j:ℕ)*(t+π)) := by
  unfold cross
  conv_lhs =>
    arg 1
    lhs
    rw [← Nat.add_sub_of_le h,pow_add]
  rw [mul_right_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    norm_pow,ray_norm hr,ray_pow,Complex.re_ofReal_mul,Complex.re_ofReal_mul,rotate_re]
  ring

end ModularTime.Gowdy.HistoryReader.Grid
