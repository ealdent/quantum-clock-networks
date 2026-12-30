import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace ModularTime.Harmonics
open Real Set MeasureTheory Filter Topology

def C (n : ℕ) (t : ℝ) := cos (n*t)
def S (n : ℕ) (t : ℝ) := sin (n*t)
def series (x : ℕ → ℝ) (t : ℝ) := ∑' i, x i*C i t

theorem Cbound (n : ℕ) (t : ℝ) : ‖C n t‖ ≤ 1 := by
  rw [C,Real.norm_eq_abs]
  exact abs_cos_le_one _

theorem ccont (i : ℕ) : Continuous (C i) := by unfold C; fun_prop
theorem scont (i : ℕ) : Continuous (S i) := by unfold S; fun_prop

theorem cos_int (i : ℤ) :
    (∫ t in Ioc (0:ℝ) π, cos ((i:ℝ)*t)) = if i = 0 then π else 0 := by
  rw [← intervalIntegral.integral_of_le pi_pos.le]
  split
  next p => simp [p]
  next p =>
    rw [intervalIntegral.integral_comp_mul_left cos (by exact_mod_cast p),
      integral_cos,sin_int_mul_pi,mul_zero,sin_zero,sub_zero,smul_zero]

theorem orthogonal {k : ℕ} (h : 0 < k) (m : ℕ) :
    (∫ t in Ioc (0:ℝ) π, C m t*C k t) = if m = k then π/2 else 0 := by
  have a : ∀ i : ℤ, IntegrableOn (fun t : ℝ => cos ((i:ℝ)*t)) (Ioc (0:ℝ) π) :=
    fun _ => (show Continuous _ by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have w : (fun t => C m t*C k t) =
      fun t : ℝ => (cos ((((m:ℤ)+k:ℤ):ℝ)*t)+cos ((((m:ℤ)-k:ℤ):ℝ)*t))/2 := by
    funext t
    simp only [C,Int.cast_add,Int.cast_natCast,Int.cast_sub,add_mul,sub_mul,cos_add,cos_sub]
    ring
  rw [w,integral_div,integral_add (a _) (a _),cos_int,cos_int,if_neg (by omega)]
  by_cases e : m=k
  · simp [e]
  rw [if_neg e,if_neg (by omega)]
  norm_num

theorem sin_pair (n k : ℕ) (t : ℝ) :
    S n t * S (k+n) t = (C k t-C (k+2*n) t)/2 := by
  have r := cos_sub ((↑(k+n:ℕ):ℝ)*t) (n*t)
  have s := cos_add ((↑(k+n:ℕ):ℝ)*t) (n*t)
  rw [show (↑(k+n:ℕ):ℝ)*t - n*t = k*t by push_cast; ring] at r
  rw [show (↑(k+n:ℕ):ℝ)*t + n*t = (↑(k+2*n:ℕ):ℝ)*t by push_cast; ring] at s
  unfold S C
  linarith

end ModularTime.Harmonics

