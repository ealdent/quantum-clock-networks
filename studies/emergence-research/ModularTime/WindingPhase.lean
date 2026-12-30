import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace ModularTime.Windings
open Real

def C (x : ℝ) := cos (2*π*x)
def S (x : ℝ) := sin (2*π*x)

theorem circle (x : ℝ) : C x^2 + S x^2 = 1 := Real.cos_sq_add_sin_sq _
theorem bc (x : ℝ) : |C x| ≤ 1 := Real.abs_cos_le_one _
theorem bs (x : ℝ) : |S x| ≤ 1 := Real.abs_sin_le_one _
theorem c0 : C 0 = 1 := by simp [C]
theorem s0 : S 0 = 0 := by simp [S]
theorem c4 : C (1/4) = 0 := by unfold C; rw [show 2*π*(1/4)=π/2 by ring, Real.cos_pi_div_two]
theorem s4 : S (1/4) = 1 := by unfold S; rw [show 2*π*(1/4)=π/2 by ring, Real.sin_pi_div_two]

theorem csub (x y : ℝ) : C (x-y) = C x*C y + S x*S y := by
  unfold C S
  rw [mul_sub, Real.cos_sub]

theorem cneg (x : ℝ) : C (-x) = C x := by simp [C]
theorem sneg (x : ℝ) : S (-x) = -S x := by simp [S]

theorem wrap (x : ℝ) (n : ℤ) : C (x-n) = C x := by
  unfold C
  rw [mul_sub, mul_comm (2*π) (n:ℝ), Real.cos_sub_int_mul_two_pi]

theorem lift {x y h : ℝ} (a : |C x-C y| ≤ h) (b : |S x-S y| ≤ h) :
    ∃ n : ℤ, |x-(n+y)| ≤ h := by
  let n := ⌊x-y+1/2⌋
  refine ⟨n, ?_⟩
  have small : |x-y-n| ≤ 1/2 := by
    rw [abs_le]; unfold n; constructor <;> linarith [Int.floor_le (x-y+1/2),Int.lt_floor_add_one (x-y+1/2)]
  have t : C (x-y-n) ≤ 1-8*(x-y-n)^2 := by
    have hh : |2*π*(x-y-n)| ≤ π := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*π)]
      linarith [mul_le_mul_of_nonneg_left small Real.pi_pos.le]
    refine (Real.cos_le_one_sub_mul_cos_sq hh).trans_eq ?_
    field_simp
    ring
  rw [wrap, csub] at t
  have s := pow_le_pow_left₀ (abs_nonneg _) a 2
  have v := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at s v
  apply le_of_sq_le_sq _ ((abs_nonneg _).trans a)
  rw [sq_abs]
  nlinarith only [s,v,t,circle x,circle y,sq_nonneg h]

theorem lipschitz (x y : ℝ) : |C x-C y| ≤ 8*|x-y| := by
  unfold C
  rw [Real.cos_sub_cos, abs_mul, abs_mul]
  have q := Real.abs_sin_le_abs (x := (2*π*x-2*π*y)/2)
  rw [show (2*π*x-2*π*y)/2 = π*(x-y) by ring,abs_mul, abs_of_pos Real.pi_pos] at q
  have := mul_le_mul (Real.abs_sin_le_one ((2*π*x+2*π*y)/2)) q
    (abs_nonneg _) (zero_le_one' ℝ)
  rw [show (2*π*x-2*π*y)/2 = π*(x-y) by ring,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg (x-y))]

end ModularTime.Windings

