import Formal.ClockPhaseCircleResolvent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
Integrate the rational comparison by differentiating a finite sum of arctangents. A zero chord contributes the zero function, including at the origin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCircle
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BandClock (node tick)
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {z : ℝ} {m n k : ℕ} {x u t : ℝ}
variable {v b : J → ℝ}
open Filter Topology


def arc (x t : ℝ) := |sin x| * arctan (t/|sin x|)
def profile (w a : I → ℝ) (t : ℝ) := ∑ i, w i * arc (a i) t
def score (w a : I → ℝ) := ∑ i, w i * |sin (a i)|

theorem derivative (x t : ℝ) : HasDerivAt (arc x) (sample x t) t := by
  by_cases e : sin x = 0
  · unfold arc
    simpa [sample,e] using hasDerivAt_const t (0:ℝ)
  have h : 0 < |sin x| := abs_pos.mpr e
  have q := (((hasDerivAt_id' t).div_const |sin x|).arctan).const_mul |sin x|
  convert q using 1
  unfold sample
  rw [← sq_abs (sin x)]
  field_simp
  ring

theorem at_zero (w a : I → ℝ) : profile w a 0 = 0 := by
  simp [profile,arc]

theorem slope (w a : I → ℝ) (t : ℝ) :
    HasDerivAt (profile w a) (curve w a t) t :=
  HasDerivAt.fun_sum (A:=fun i v => w i * arc (a i) v)
    (fun i _ => (derivative (a i) t).const_mul (w i))

theorem arc_limit (x : ℝ) : Tendsto (arc x) atTop (𝓝 (|sin x| *(π/2))) := by
  by_cases e : sin x = 0
  · unfold arc
    simp [e]
  have h := tendsto_id.atTop_div_const (abs_pos.mpr e)
  exact (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop |>.comp h).const_mul _

theorem endpoint (w a : I → ℝ) :
    Tendsto (profile w a) atTop (𝓝 (score w a * (π/2))) := by
  unfold score
  simp only [sum_mul,mul_assoc]
  exact tendsto_finset_sum (f:=fun i t => w i * arc (a i) t)
    univ fun i _ => (arc_limit (a i)).const_mul (w i)

end ClockNetwork.PhaseCircle
