import Formal.ClockInterveneBands
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! An exact Schrödinger solution on the original Hamiltonian.
In this comparison t is an imposed wait, not a clock outcome. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Complex Finset
open scoped Real

def tick (t : ℝ) : ℂ := exp ((-t : ℝ) * I)
def timed (i j : Bool) (t : ℝ) := trial i j (running (tick t))

theorem tick_on_circle (t : ℝ) : normSq (tick t) = 1 := by
  rw [normSq_eq_norm_sq,tick,norm_exp_ofReal_mul_I,one_pow]

theorem tick_real (t : ℝ) : (tick t).re = Real.cos t := by
  rw [tick,exp_mul_I,← ofReal_cos,← ofReal_sin]
  simp
  rw [← ofReal_cos,ofReal_re]

theorem tick_deriv (t : ℝ) :
    HasDerivAt tick (-I * tick t) t := by
  have a : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
  unfold tick
  simpa [mul_comm] using (a.ofReal_comp.mul_const I).cexp

theorem timed_start (i j : Bool) : timed i j 0 = trial i j ready := by
  simp [timed,tick,start]

theorem timed_law (i j : Bool) (t : ℝ) (x : Bits) :
    device (timed i j t) x =
      tick t * band i j 1 x + 2*(tick t)^2 * band i j 2 x := by
  have h : timed i j t = band i j 0 + tick t • band i j 1 + (tick t)^2 • band i j 2 :=
    funext (synthesis i j (tick t))
  rw [h,H_add,H_add,H_scalar,H_scalar,eigen_band,eigen_band,eigen_band]
  norm_num
  ring

theorem schrodinger (i j : Bool) (t : ℝ) (x : Bits) :
    HasDerivAt (fun u => timed i j u x) (-I * device (timed i j t) x) t := by
  have h (u : ℝ) : timed i j u x = band i j 0 x + tick u * band i j 1 x +
      (tick u)^2 * band i j 2 x := synthesis i j (tick u) x
  simp_rw [h]
  rw [timed_law]
  have d := tick_deriv t
  convert ((hasDerivAt_const t (band i j 0 x)).add (d.mul_const (band i j 1 x))).add
    ((d.pow 2).mul_const (band i j 2 x)) using 1
  push_cast
  ring

theorem timed_rate (i j : Bool) (t : ℝ) :
    (born (dm (timed i j t)) (accept i j)).re = (1+Real.cos t)/2 := by
  rw [timed,phase_rate i j (tick_on_circle _),tick_real]

theorem two_delays (i j : Bool) :
    (born (dm (timed i j 0)) (accept i j)).re = 1 ∧
    (born (dm (timed i j π)) (accept i j)).re = 0 := by
  rw [timed_rate,timed_rate,Real.cos_zero,Real.cos_pi]
  norm_num

end ClockNetwork.Intervene.Relay
