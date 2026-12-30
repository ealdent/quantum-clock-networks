import ModularTime.Record
import Mathlib.Topology.Order.IntermediateValue

/-! Fixed readout if the input commutes with one of the two signs.
Decompose into sign eigenvectors and interchange outcome labels if needed.
The upper bound is a sum of squares with sharp scalar coefficients. -/
namespace ModularTime.Swap.Diagonal
open Real Finset
noncomputable section
variable {V W Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype Y]

structure Dual (l t r : ℝ) : Prop where
  lo : 1/4 ≤ l
  hi : l ≤ 1/3
  pos : 2 ≤ t
  ref : 0 < r
  square : t^2 - 2*t = (1-l)^2
  linear : r*(t+1-2*l) = t

def part (c w x : W) := max |‖c‖^2 + 2*inner ℝ c w| |2*inner ℝ c x|

def advantage (c w x : Y → W) :=
  (∑ y, (‖c y‖^2 + part (c y) (w y) (x y))) / 4

theorem cross (u v : W) {d t b : ℝ} (p : 0 < t) (h : d^2 ≤ t*b) :
    2*d*inner ℝ u v ≤ t*‖v‖^2 + b*‖u‖^2 := by
  have a := sq_nonneg ‖d • u - t • v‖
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,sq_abs,sq_abs] at a
  apply le_of_mul_le_mul_left _ p
  linarith only [a, mul_le_mul_of_nonneg_right h (sq_nonneg ‖u‖)]

theorem local_bound (c w x : W) {l t r : ℝ} (h : Dual l t r) :
    ‖c‖^2 + part c w x ≤ t * (‖c‖^2 + ‖w‖^2) + 2*l*inner ℝ c w + r*‖x‖^2 := by
  have pt : 0 < t := by linarith [h.pos]
  have nr := mul_nonneg h.ref.le (sq_nonneg ‖x‖)
  unfold part
  rw [← le_sub_iff_add_le', max_le_iff, abs_le, abs_le]
  refine ⟨⟨?_,?_⟩,?_⟩
  · have q : (-1-l)^2 ≤ t*t := by nlinarith [h.pos,h.lo,h.hi]
    linarith only [cross c w pt q, nr]
  · have q : (1-l)^2 ≤ t*(t-2) := by linarith [h.square]
    linarith only [cross c w pt q, nr]
  · have q : (-l)^2 ≤ t*(t-1-1/r) := by
      have m : t*(1/r) = t+1-2*l := by
        rw [← mul_div_assoc,mul_one,div_eq_iff h.ref.ne',mul_comm, h.linear]
      linarith only [h.square, m]
    have u := cross c w pt q
    have i : (1:ℝ)^2 ≤ r*(1/r) := by rw [mul_one_div_cancel h.ref.ne']; norm_num
    have j : (-1:ℝ)^2 ≤ r*(1/r) := by simpa using i
    constructor
    · linarith only [u,cross c x h.ref j]
    · linarith only [u,cross c x h.ref i]

theorem fixed_limit (c w x : Y → W) {l t r : ℝ} (h : Dual l t r)
    (total : ∑ y, (‖c y‖^2 + ‖w y‖^2) = 1) (unit : ∑ y, ‖x y‖^2 = 1)
    (orth : ∑ y, inner ℝ (c y) (w y) = 0) : advantage c w x ≤ (t+r)/4 := by
  unfold advantage
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  apply (sum_le_sum fun y _ => local_bound (c y) (w y) (x y) h).trans
  rw [sum_add_distrib,sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    total,unit,orth]
  linarith

def mult (l : ℝ) := 1 + √(1+(1-l)^2)
def residual (l : ℝ) := (1-l)*(mult l+1-2*l)^2 - (2*mult l+1-l)

theorem mult_eq (l : ℝ) : (mult l)^2 - 2*mult l = (1-l)^2 := by
  unfold mult
  linarith only [sq_sqrt (show 0 ≤ 1+(1-l)^2 by positivity)]

theorem mult_ge (l : ℝ) : 2 ≤ mult l := by
  have h := sqrt_le_sqrt (show (1:ℝ) ≤ 1+(1-l)^2 by linarith [sq_nonneg (1-l)])
  rw [sqrt_one] at h
  unfold mult
  linarith

theorem feasible {l : ℝ} (lo : 1/4 ≤ l) (hi : l ≤ 1/3) :
    Dual l (mult l) (mult l / (mult l + 1-2*l)) := by
  have ht := mult_ge l
  have n : 0 < mult l + 1-2*l := by linarith
  exact ⟨lo,hi,ht,div_pos (by linarith) n,mult_eq l,div_mul_cancel₀ _ n.ne'⟩

theorem calibration :
    ∃ l t r : ℝ, Dual l t r ∧ (1-l)*(t+1-2*l)^2 = t^2+l*(1-l) := by
  have a : 0 ≤ residual (1/4) := by
    unfold residual
    linarith only [mult_eq (1/4),mult_ge (1/4)]
  have b : residual (1/3) ≤ 0 := by
    unfold residual
    linarith only [mult_eq (1/3),mult_ge (1/3)]
  have c : Continuous residual := by unfold residual mult; fun_prop
  obtain ⟨l,hl,root⟩ := intermediate_value_Icc' (show (1:ℝ)/4 ≤ 1/3 by norm_num)
    c.continuousOn (Set.mem_Icc.mpr ⟨b,a⟩)
  refine ⟨l,_,_,feasible hl.1 hl.2,?_⟩
  unfold residual at root
  linarith only [root,mult_eq l]

end
end ModularTime.Swap.Diagonal
