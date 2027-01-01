import SliceWeylProbe
import Mathlib.Analysis.PSeries

/-! # The difference of the axial and Euclidean recoil costs on the line (n,1,1) -/
noncomputable section
namespace ADM.Slice.Tidal.Recoil
open Filter MeasureTheory Set WaveSharp AddCircle
open scoped Real Topology ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000
variable {δ : ℝ}

/-- Relative excess of the sum of the three axial costs over the direct Euclidean cost. -/
def excess (n : ℤ) : ℝ :=
  (|(n:ℝ)| + 2) / Real.sqrt ((n:ℝ)^2 + 2) - 1

theorem excess_pos (n : ℤ) : 0 < excess n := by
  rw [excess,sub_pos,lt_div_iff₀ (by positivity),one_mul]
  apply (Real.sqrt_lt' (by positivity)).mpr
  nlinarith [sq_abs (n:ℝ),abs_nonneg (n:ℝ)]

theorem excess_zero : excess 0 = Real.sqrt 2 - 1 := by
  simp only [excess,Int.cast_zero,abs_zero,zero_add,zero_pow (by decide : 2 ≠ 0)]
  congr 1
  rw [div_eq_iff (by positivity : Real.sqrt 2 ≠ 0),← sq,Real.sq_sqrt (by norm_num)]

theorem excess_neg (n : ℤ) : excess (-n) = excess n := by
  simp only [excess,Int.cast_neg,abs_neg,neg_sq]

theorem excess_bound (n : ℤ) :
    excess n ≤ 2 / Real.sqrt ((n:ℝ)^2 + 2) := by
  have hd : 0 < Real.sqrt ((n:ℝ)^2 + 2) := by positivity
  have hi : |(n:ℝ)| ≤ Real.sqrt ((n:ℝ)^2 + 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [excess,div_sub_one hd.ne',div_le_div_iff_of_pos_right hd]
  linarith

theorem excess_le_two (n : ℤ) : excess n ≤ 2 := by
  apply (excess_bound n).trans
  apply div_le_self (by norm_num)
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (n:ℝ)])

theorem excess_summable_sq : Summable (fun n : ℤ => (excess n)^2) := by
  have h : Summable (fun n : ℤ => 1/(n:ℝ)^2) :=
    Real.summable_one_div_int_pow.mpr (by decide)
  have g : Summable (fun n : ℤ => if n = 0 then (4:ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by intro n hn; simp_all)
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
    ((h.mul_left 4).add g)
  change (excess n)^2 ≤ 4 * (1/(n:ℝ)^2) + (if n = 0 then (4:ℝ) else 0)
  by_cases hn : n = 0
  · subst n
    norm_num
    nlinarith [excess_pos 0,excess_le_two 0]
  · have hp : 0 < |(n:ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
    have hi : |(n:ℝ)| ≤ Real.sqrt ((n:ℝ)^2+2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have e := (excess_bound n).trans (div_le_div_of_nonneg_left (by norm_num) hp hi)
    refine (pow_le_pow_left₀ (excess_pos n).le e 2).trans ?_
    rw [div_pow,sq_abs,if_neg hn,add_zero]
    exact le_of_eq (by ring)

theorem profile_le (hd : 0 < δ) (hu : δ ≤ 1) (n : ℤ) :
    (Smear.profile hd hu).a n ≤ 1 := by
  change weight (δ/2) n * Smear.window (δ/4) n ^ 4 ≤ 1
  refine (mul_le_of_le_one_right (weight_pos _ _) ?_).trans
    (weight_le (by positivity) (by linarith) _)
  exact (le_abs_self _).trans (by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (Smear.window_le _ _))

#print axioms excess_zero
#print axioms excess_summable_sq
#print axioms profile_le

end ADM.Slice.Tidal.Recoil
