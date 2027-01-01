import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! First integrals for any finite set of distinct band energies.
No seam condition is needed for conservation along an open cell. -/
noncomputable section
namespace ClockFlow.Tick
open Finset
variable {ι : Type*} {s : Finset ι} {freq : ι → ℝ} {x v : ι → ℝ → ℝ}
    {t k : ℝ} {i j : ι}

structure Motion (freq : ι → ℝ) (x v : ι → ℝ → ℝ) (t k : ℝ) : Prop where
  pos : ∀ i, HasDerivAt (x i) (v i t) t
  vel : ∀ i, HasDerivAt (v i) ((freq i-k)*x i t) t

def wr (x v : ι → ℝ → ℝ) (i j : ι) (t : ℝ) :=
  x i t*v j t - x j t*v i t

theorem skew (x v : ι → ℝ → ℝ) (i j : ι) (t : ℝ) :
    wr x v i j t = -wr x v j i t := by unfold wr; ring

theorem wr_slope (m : Motion freq x v t k) (i j : ι) :
    HasDerivAt (wr x v i j) ((freq j-freq i)*x i t*x j t) t := by
  convert ((m.pos i).fun_mul (m.vel j)).sub ((m.pos j).fun_mul (m.vel i)) using 1
  ring

theorem summand (m : Motion freq x v t k) (inj : Function.Injective freq) (i j : ι) :
    HasDerivAt (fun u => (wr x v i j u)^2/(freq j-freq i))
      (2*x i t*(wr x v i j t*x j t)) t := by
  convert ((wr_slope m i j).pow 2).div_const (freq j-freq i) using 1
  by_cases h : j=i
  · subst j; simp [wr]
  have n : freq j - freq i ≠ 0 := sub_ne_zero.mpr (inj.ne h)
  field_simp
  ring

def invariant (s : Finset ι) (freq : ι → ℝ) (x v : ι → ℝ → ℝ) (i : ι) (t : ℝ) :=
  x i t^2+∑ j ∈ s, (wr x v i j t)^2/(freq j-freq i)

theorem inner_sum (x v : ι → ℝ → ℝ) (unit : ∑ j ∈ s, (x j t)^2 = 1)
    (tan : ∑ j ∈ s, x j t*v j t = 0) (i : ι) :
    ∑ j ∈ s, wr x v i j t*x j t = -v i t := by
  calc
    _ = ∑ j ∈ s, (x i t*(x j t*v j t) - v i t*(x j t)^2) := by
      exact sum_congr rfl fun j _ => by unfold wr; ring
    _ = _ := by rw [sum_sub_distrib,← mul_sum,← mul_sum,tan,unit]; ring

theorem conserved (m : Motion freq x v t k) (inj : Function.Injective freq)
    (unit : ∑ j ∈ s, (x j t)^2 = 1) (tan : ∑ j ∈ s, x j t*v j t = 0) (i : ι) :
    HasDerivAt (invariant s freq x v i) 0 t := by
  have a := HasDerivAt.fun_sum (u := s) (fun j _ => summand m inj i j)
  convert ((m.pos i).pow 2).add a using 1
  rw [← mul_sum,inner_sum x v unit tan]
  ring

theorem energy (m : Motion freq x v t k) (tan : ∑ j ∈ s, x j t*v j t = 0) :
    HasDerivAt (fun u => ∑ j ∈ s, ((v j u)^2-freq j*(x j u)^2)) 0 t := by
  have a := HasDerivAt.fun_sum (u := s) (fun j _ =>
    ((m.vel j).pow 2).sub (((m.pos j).pow 2).const_mul (freq j)))
  convert a using 1
  rw [show (0:ℝ) = -2*k*(∑ j ∈ s, x j t*v j t) by rw [tan,mul_zero],mul_sum]
  apply sum_congr rfl
  intro j _
  ring

end ClockFlow.Tick
