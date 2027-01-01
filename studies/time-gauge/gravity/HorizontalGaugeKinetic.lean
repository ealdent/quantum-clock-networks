import ForcedMetricAlgebra
import HorizontalGaugeCovariance

/-! # Two adapted coordinates for the actual DeWitt symbol

For the integrated test qᵢᵢ and constant lapse, the corresponding
kinetic vector translates U=v/qᵢᵢ by a constant and fixes
Z=log v + (log qᵢᵢ)/2. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic

open ADM.Quantum.Forced

variable {A : Type} [CommRing A] [Algebra ℝ A] {C : Chart A}

def velocity (g : Metric C) (N : A) (i : I) :=
  (Symbol.A g N (selector i i,0)).1

theorem diagonal (g : Metric C) (N : A) (i : I) :
    velocity g N i i i = N * g.w * half A * (g.q i i)^2 := by
  simp only [velocity,Symbol.A_eq,Symbol.K,both_selector i i,pair_comm g.q,
    pair_selector i i g.sq,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem volume_change (g : Metric C) (N : A) (i : I) :
    g.dv (both g.b (velocity g N i)) = -N * (half A)^2 * g.q i i := by
  rw [Metric.dv,pair_both _ _ _ g.sb,pair_comm (velocity _ _ _),both_act,
    sym_transpose g.sb,← act_assoc,g.inverse,delta_act,velocity,Symbol.A_eq]
  simp only [Symbol.K,pair_mul,pair_sub,pair_comm g.b g.q,g.trace_dim,
    pair_both _ g.b (selector i i) g.sq,g.lower_inverse,pair_comm g.q (selector i i),pair_selector i i g.sq]
  linear_combination -(half A)^2 * N * g.q i i * g.volume -
    half A * g.v * N * g.w * g.q i i * (two_half (R:=A))

def U (v F : ℝ) : ℝ := v / F
def Z (v F : ℝ) : ℝ := Real.log v + Real.log F / 2

variable {v F : ℝ → ℝ} {N : ℝ}

/-- The common multiplier N can include the derivative of an
outer bounded function applied to the integrated coordinate. -/
theorem translated (hv : 0 < v 0) (hf : 0 < F 0)
    (h1 : HasDerivAt v (-N * F 0 / 4) 0)
    (h2 : HasDerivAt F (N * F 0 ^ 2 / (2*v 0)) 0) :
    HasDerivAt (fun t => U (v t) (F t)) (-3*N/4) 0 := by
  convert h1.div h2 hf.ne' using 1
  field_simp
  ring

theorem fixed (hv : 0 < v 0) (hf : 0 < F 0)
    (h1 : HasDerivAt v (-N * F 0 / 4) 0)
    (h2 : HasDerivAt F (N * F 0 ^ 2 / (2*v 0)) 0) :
    HasDerivAt (fun t => Z (v t) (F t)) 0 0 := by
  convert (h1.log hv.ne').add ((h2.log hf.ne').div_const 2) using 1
  field_simp
  ring

#print axioms diagonal
#print axioms volume_change
#print axioms translated
#print axioms fixed
end Kinetic
end ADM.MovingGauge.Horizontal
