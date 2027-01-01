import ModularTime.AreaGridOrthogonal

/-! The centered m points have vanishing low moments. They maximize
the squared numerator of the geometric sum for every radius. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Grid
open Real Finset MeasureTheory Set
set_option maxHeartbeats 1150000

def center (m j : ℕ) : ℝ := (2*(j:ℝ)+1-m)*π/m

def uniform (m : ℕ) : Measure (Fin m) := ENNReal.ofReal (1/(m:ℝ)) • Measure.count

variable {m k : ℕ}

instance uniform_prob (m : ℕ) [NeZero m] : IsProbabilityMeasure (uniform m) where
  measure_univ := by
    rw [uniform,Measure.smul_apply,smul_eq_mul,← Finset.coe_univ,Measure.count_apply_finset,
      card_univ,Fintype.card_fin,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity),one_div,inv_mul_cancel₀
        (by exact_mod_cast NeZero.ne m : (m:ℝ) ≠ 0),ENNReal.ofReal_one]

theorem uniform_mean (m : ℕ) (f : ℕ → ℝ) :
    (∫ j, f j.val ∂uniform m) = (∑ j ∈ range m, f j) / m := by
  rw [uniform,integral_smul_measure,integral_count,Fin.sum_univ_eq_sum_range,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,one_div,inv_mul_eq_div]

theorem center_mem {j : ℕ} (hj : j < m) : |center m j| < π := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
  rw [abs_lt,center,lt_div_iff₀ hm,div_lt_iff₀ hm]
  constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) pi_pos.le,
    mul_le_mul_of_nonneg_right h pi_pos.le,pi_pos]

theorem period_nat (k : ℕ) : rotate (2*π*k) = 1 := by
  rw [show (2:ℝ)*π*k = k*(π+π) by ring,← rotate_nat,rotate_add,rotate_pi]
  simp

theorem grid_power (hm : 0 < m) (r : ℝ) (j : ℕ) :
    ray r (center m j) ^ m = -(↑(r^m) : ℂ) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [ray_pow,show (m:ℝ)*(center m j + π) = 2*π*j+π by
    unfold center; field_simp; ring,rotate_add,period_nat,rotate_pi,one_mul,mul_neg_one]

theorem block_center (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    ‖block m r (center m j)‖^2 * denom r (center m j) = (1+r^m)^2 := by
  rw [block_identity,grid_power hm,neg_sub_left, norm_neg,← Complex.ofReal_one,
    ← Complex.ofReal_add,Complex.norm_real,norm_eq_abs,abs_of_nonneg (by positivity)]

private theorem step_ne (h0 : 0 < k) (hk : k < m) :
    rotate (k*(2*π/m)) ≠ 1 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp : 0 < (k:ℝ) := by exact_mod_cast h0
  have hu : (k:ℝ) < m := by exact_mod_cast hk
  have he : 0 < sin (k*π/m) := sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ hm).mpr (by nlinarith [pi_pos]))
  intro hn
  have hc := congrArg Complex.re hn
  rw [rotate_re,Complex.one_re,show (k:ℝ)*(2*π/m) = 2*(k*π/m) by ring,cos_two_mul'] at hc
  nlinarith [sin_sq_add_cos_sq (k*π/m),sq_pos_of_pos he]

theorem grid_fourier (h0 : 0 < k) (hk : k < m) :
    (∑ j ∈ range m, rotate (k * center m j)) = 0 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  let step := rotate (k*(2*π/m))
  have he : step ^ m = 1 := by
    unfold step
    rw [rotate_nat,show (m:ℝ)*(k*(2*π/m)) = 2*π*k by field_simp,period_nat]
  have hs : (∑ j ∈ range m, step^j) = 0 :=
    (mul_eq_zero.mp ((geom_sum_mul step m).trans (sub_eq_zero.mpr he))).resolve_right
      (sub_ne_zero.mpr (step_ne h0 hk))
  have hf (j : ℕ) : rotate (k * center m j) = rotate (k * center m 0) * step^j := by
    unfold step
    rw [rotate_nat,← rotate_add]
    congr 1
    unfold center
    push_cast
    ring
  rw [sum_congr (s₁:=range m) rfl (fun j _ => hf j),← Finset.mul_sum,hs,mul_zero]

theorem centered_cancel (m : ℕ) : Cancels m (uniform m) (fun j => center m j.val) := by
  intro k hk hkm
  have h := congrArg Complex.re (grid_fourier hk hkm)
  rw [Complex.re_sum,Complex.zero_re] at h
  simp_rw [rotate_re] at h
  rw [uniform_mean m (fun j => cos (k * center m j)),h,zero_div]


def variance (m : ℕ) : ℝ := π^2/3 * (1 - 1/(m:ℝ)^2)

private theorem square_sum (m n : ℕ) :
    (∑ j ∈ range n, (2*(j:ℝ)+1-m)^2) =
      n * (4*(n:ℝ)^2-6*n*m+3*(m:ℝ)^2-1)/3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem center_variance (m : ℕ) [NeZero m] :
    (∫ j, center m j.val ^ 2 ∂uniform m) = variance m := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [uniform_mean m (fun j => center m j ^ 2)]
  simp only [center,div_pow,mul_pow,← Finset.sum_div,← Finset.sum_mul,
    square_sum,variance]
  field_simp
  ring

end ModularTime.Gowdy.HistoryReader.Grid
