import TorusMetricNormal
import LatticeAtlasWindow

/-! # The same analytic radius controls lapse and shift at every atlas point -/
noncomputable section
namespace ADM.Quantum.TorusMetric
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open LatticeChart LatticeAtlas
open TorusModuli.Hamilton (motion motion_eq)
open EinsteinKinetic (T size scaled_q size_mul size_cancel lie_size T_scale T_scaleR)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {z : E → Q} {d : E → ℝ} {A B Y : Mat E} {M D c : ℝ}

/-- Drift before undoing the joint normalization. -/
def block (z : E → Q) (d : E → ℝ) (P : Mat E) (s : E) :=
  d s • bend (z s) (P s)

theorem budget (w : Patch z d B A M D) (hy : Mcost Y (2*M)) :
    Mcost (block z d (B+Y)) (D * (2*(108*(3*M)))) := by
  have hp := (w.data.add hy).mono (show M^2+2*M ≤ 3*M by
    nlinarith [w.rad.pos,w.rad.le])
  have h₁ := w.q.both hp
  have h₂ := w.q.pair hp
  intro i j
  have h₃ := ((h₁ i j).scale 2).sub (h₂.mul (w.q i j))
  refine (w.factor.times (f:=d) (w.inv.mul (h₃.mono ?_)))
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by ring)

theorem small (w : Patch z d B A M D) :
    M + 2 * (D * (2*(108*(3*M)))) ≤ 1/1000 := by
  have h := w.rad.step
  unfold variationRate at h
  have h₁ := w.factor.nonneg
  have h₂ := w.rad.pos.le
  linarith only [h,h₂,mul_nonneg h₁ h₂,mul_nonneg h₁ (sq_nonneg M)]

#print axioms budget
#print axioms small

end ADM.Quantum.TorusMetric
