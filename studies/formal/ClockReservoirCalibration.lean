import Formal.ClockReservoirRestore

/-!
On every physical input the observable is exactly a
mixture of the desired effect with a uniform answer.
The correction accounts for energy populations as well
as coherences.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Witness Selection
variable {H : Operator X} (B : Basis H I)
variable (r : Reference Y) (T : Shift B.energy r Z)
variable (A : Operator I) (m : ℕ) (t : ℝ) (x : I → ℂ)
theorem restored_diag :
    diagMean (restore t A m) x =
      share t m * diagMean A x + dust t m * (weight x - diagMean A x) := by
  rw [← backup_exact]
  unfold diagMean
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [corrected,← backup]
  ring

theorem averaged (u : X → ℂ) :
    mean (reading B r T (restore T.visibility A m)) (product u r.state) =
      signal T.visibility m * mean A (component B u) + dust T.visibility m * weight u := by
  have g : weight (component B u) = weight u := by
    apply Complex.ofReal_injective
    rw [← dot_self,parseval,dot_self]
  rw [reduce,corrected,restored_diag,g,signal,dust]
  ring

variable (M : Operator X)
def device := reading B r T (restore T.visibility (pullback (synth B) M) m)
def mixed := (signal t m:ℂ) • M + (dust t m:ℂ) • (1:Operator X)

theorem calibrated (u : X → ℂ) :
    mean (device B r T m M) (product u r.state) = mean (mixed m T.visibility M) u := by
  rw [device,averaged,mean,pull_form,decode,mixed,mean,LinearMap.add_apply,dot_add_r,
    LinearMap.smul_apply,LinearMap.smul_apply,Module.End.one_apply,dot_scale_r,dot_scale_r,
    dot_self,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.ofReal_re]

end ClockNetwork.Reservoir
