import Frontiers.path_capacity.extensions.ClockLength
import Frontiers.path_capacity.extensions.DialSpectrum

/-! The same fixed Hamiltonian generates every point of the curve.
The three dates are 0, 1/2 and 1. The energy law and the prior on
dates are different distributions. -/
namespace PathClock
open Real Matrix SignalInfo SignalRead PathMoments PathCode Finset Filter Topology
open scoped MatrixOrder ComplexOrder
noncomputable section

namespace Dial
def clock : Clock 3 where
  energy := ![-2,0,2]
  p := ![9/32,7/16,9/32]
  pos i := by fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_succ]

def weights : Fin 3 → ℝ := ![7/16,1/8,7/16]

theorem positive (i) : 0 < weights i := by fin_cases i <;> norm_num [weights]
theorem sum : ∑ i, weights i = 1 := by norm_num [weights,Fin.sum_univ_succ]

theorem full_cost (L : ℝ) : clock.source.budget L ↔ 3/2 ≤ L := by
  have k : clock.variance = (3/2)^2 := by
    norm_num [Clock.variance,Clock.mean,clock,Fin.sum_univ_succ]
  rw [clock.length_iff,Clock.spread,k,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3/2)]

theorem full_wave (s : ℝ) :
    clock.amplitude s = ((7+9*cos (2*s))/16 : ℝ) := by
  have e (x : ℝ) : star (wave x) + wave x = 2 * (cos x : ℂ) := by
    apply Complex.ext <;> simp [wave_re,-Complex.ofReal_cos]
    ring
  have t : wave 0 = 1 := by simp [wave]
  simp only [Clock.amplitude,clock,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    neg_mul,wave_neg,zero_mul,t,mul_one,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  simp only [Finset.univ_eq_empty,Finset.sum_empty]
  linear_combination 9 / 32 * e (2*s)

theorem half : clock.amplitude (1/2) = (near : ℂ) := by
  rw [full_wave,show (2:ℝ)*(1/2)=1 by norm_num]
  rfl

theorem whole : clock.amplitude 1 = (far : ℂ) := by
  rw [full_wave,far,cos_two_mul]
  congr 1
  ring

theorem zero : clock.amplitude 0 = 1 := by
  rw [full_wave,mul_zero,cos_zero]
  norm_num

theorem even (x : ℝ) : clock.amplitude (-x) = clock.amplitude x := by
  rw [full_wave,full_wave,mul_neg,cos_neg]

end Dial
end
end PathClock
