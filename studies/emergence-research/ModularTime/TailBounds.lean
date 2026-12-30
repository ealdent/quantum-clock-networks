import Frontiers.path_capacity.extensions.GaussianScale
import Mathlib.Tactic.FieldSimp

/-! Uniform numerical constants for both tails. Exponential comparisons
use rational bounds, convexity and monotonicity only. -/
namespace ModularTime.Mixed
open Real Finset ClockStationary
noncomputable section

def cutoff : ℝ := 73/50
def rest (d : ℝ) := penalty d - d/1000
def radius (d : ℝ) := (3-d)/2

theorem cutoff_pos : 1 < cutoff := by norm_num [cutoff]

theorem at_cutoff : G cutoff ≤ 1/70 := by
  have k : (70:ℝ) < exp (2*cutoff^2) := by
    have a : (2.718:ℝ)^4 < exp (4:ℝ) := by simpa using e_power 4 (by decide)
    have b := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.0658+1 by norm_num) (add_one_le_exp _) 4
    have q := mul_le_mul a.le b (by norm_num) (exp_pos _).le
    rw [← Real.exp_nat_mul,← exp_add] at q
    norm_num at q
    norm_num [cutoff]
    linarith only [q]
  rw [G,neg_mul,exp_neg]
  exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)

theorem cutoff_large {d : ℝ} (lo : 3/40 ≤ d) (hi : d ≤ 1/3) :
    201/100 * G (radius d) ≤ rest d := by
  have v : exp (31/40) ≤ (275:ℝ)/120 := by
    have k := mul_le_mul_of_nonneg_left (add_one_le_exp (9/40)) (exp_pos (31/40)).le
    rw [← exp_add, show (31:ℝ)/40+9/40=1 by norm_num] at k
    linarith only [k,exp_one_lt_d9]
  let t := (d-3/40)*120/31
  have a : 0 ≤ t := by unfold t;linarith
  have b : 0 ≤ 1-t := by unfold t;linarith
  have line : exp (3*(d-3/40)) ≤ 1+5*(d-3/40) := by
    have e := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (31/40:ℝ)) b a (by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,exp_zero] at e
    rw [show t*(31/40) = 3*(d-3/40) by unfold t;ring] at e
    have n := mul_le_mul_of_nonneg_left v a
    unfold t at e n
    linarith only [e,n]
  have k : G (radius d) ≤ 1/70*(1+5*(d-3/40)) := by
    apply le_trans _ (mul_le_mul at_cutoff line (exp_pos _).le (by norm_num))
    rw [G,G,← exp_add,exp_le_exp]
    unfold radius cutoff
    nlinarith only [lo,sq_nonneg (d-3/40)]
  apply (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 201/100)).trans
  unfold rest penalty
  have hp : 0 < 1+4*d := by linarith
  field_simp
  nlinarith only [lo,hi,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

theorem cutoff_small {d : ℝ} (lo : 0 ≤ d) (hi : d ≤ 3/40) :
    5*d^2 ≤ rest d := by
  unfold rest penalty
  rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
  have a := mul_nonneg lo (sub_nonneg.mpr hi)
  have b := mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hi)
  linarith only [a,b,lo]

theorem small {d : ℝ} (lo : 0 ≤ d) (hi : d ≤ 1/3) :
    0 ≤ rest d ∧ rest d ≤ penalty d ∧ penalty d ≤ 1/14 := by
  unfold rest penalty
  have p : 0 < 2*(1+4*d) := by positivity
  refine ⟨sub_nonneg.mpr ((le_div_iff₀ p).mpr ?_),by linarith,(div_le_iff₀ p).mpr ?_⟩
  · nlinarith
  · linarith

/-- Bound the increase of the cubic term by one exponential. -/
def allow (d r : ℝ) := 68*d^2*cutoff^3*exp (3/4*(r^2-cutoff^2))

theorem allow_nonneg (d r : ℝ) : 0 ≤ allow d r := by unfold allow cutoff;positivity

theorem cubic {r : ℝ} (d : ℝ) (h : cutoff ≤ r) : 68*d^2*r^3 ≤ allow d r := by
  have c : 0 < cutoff := lt_trans zero_lt_one cutoff_pos
  have a : r ≤ cutoff*exp ((r-cutoff)/cutoff) := by
    have m := mul_le_mul_of_nonneg_left (add_one_le_exp ((r-cutoff)/cutoff)) c.le
    rw [mul_add,mul_div_cancel₀ _ c.ne'] at m
    linarith
  have b := pow_le_pow_left₀ (c.le.trans h) a 3
  rw [mul_pow,← exp_nat_mul] at b
  have z : (3:ℕ)*((r-cutoff)/cutoff) ≤ (3:ℝ)/4*(r^2-cutoff^2) := by
    norm_num [cutoff] at h ⊢
    nlinarith only [h,sq_nonneg (r-73/50)]
  unfold allow
  rw [mul_assoc (68*d^2)]
  exact mul_le_mul_of_nonneg_left (b.trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr z) (by positivity))) (by positivity)

theorem move {r s : ℝ} (d : ℝ) :
    allow d r * (G r - G s) ≤ (8/5)*(allow d r*G r - allow d s*G s) := by
  have aux := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (2*(s^2-r^2)))
    (by norm_num : (0:ℝ) ≤ 5/8) (by norm_num : (0:ℝ) ≤ 3/8) (by norm_num)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at aux
  have k := mul_le_mul_of_nonneg_left aux (mul_nonneg (allow_nonneg d r) (positive s).le)
  have a : G s * exp (2*(s^2-r^2)) = G r := by
    unfold G
    rw [← exp_add]
    congr 1
    ring
  have b : allow d r * exp (3/8*(2*(s^2-r^2))) = allow d s := by
    unfold allow
    rw [mul_assoc,← exp_add]
    congr 2
    ring
  linarith only [k,congrArg (fun z => z * G s) b,congrArg (fun z => allow d r * z) a]

end
end ModularTime.Mixed
