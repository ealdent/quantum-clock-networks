import GowdyVolumeUVSum
import GowdyVolumeUVDirect
import GowdyVolumeUVCdf

/-! # Signed scale superpositions and their unitary history -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

abbrev State := Kin Radiation

def calibrated (r : ℝ → ℝ) (k a b : ℝ) : Op Radiation :=
  phased (k * (r b - r a)) (tower k a b)

theorem calibrated_regular (r : ℝ → ℝ) (a b : ℝ) :
    VolumeUVDirect.Regular (fun k => calibrated r k a b) := by
  intro k hk x
  have h : ContinuousAt (fun j => tower j a b x) k :=
    (tower_continuousAt (p := (k,a,b)) hk x).comp (f := fun j => (j,a,b))
      (continuousAt_id.prodMk_nhds continuousAt_const)
  exact (phase_cont.continuousAt.comp (continuousAt_id.mul continuousAt_const)).smul h

theorem calibrated_self (r : ℝ → ℝ) (k a : ℝ) (x : Radiation) :
    calibrated r k a a x = x := by
  rw [calibrated,phased_apply,tower_self,sub_self,mul_zero,phase_zero,one_smul]

theorem calibrated_comp (r : ℝ → ℝ) (k a b c : ℝ) (x : Radiation) :
    calibrated r k b c (calibrated r k a b x) = calibrated r k a c x := by
  simp only [calibrated,phased_apply,map_smul,tower_comp,smul_smul,← phase_add]
  rw [show k*(r b-r a)+k*(r c-r b) = k*(r c-r a) by ring]

def flow (r : ℝ → ℝ) (a b : ℝ) : Op State :=
  direct (fun k => calibrated r k a b) (calibrated_regular r a b)

theorem flow_ae (r : ℝ → ℝ) (a b : ℝ) (x : State) :
    ∀ᵐ k : ℝ, flow r a b x k = phase (k * (r b - r a)) • tower k a b (x k) :=
  direct_ae (calibrated_regular r a b) x

theorem flow_self (r : ℝ → ℝ) (a : ℝ) (x : State) : flow r a a x = x :=
  direct_id (calibrated_regular r a a) (fun k _ => calibrated_self r k a) x

theorem flow_comp (r : ℝ → ℝ) (a b c : ℝ) (x : State) :
    flow r b c (flow r a b x) = flow r a c x :=
  direct_comp (calibrated_regular r a b) (calibrated_regular r b c)
    (calibrated_regular r a c) (fun k _ => calibrated_comp r k a b c) x

/-- With the geometric drift use r(b) = 3b/4. Other continuous choices
of volume origin also give a propagator on the whole real line. -/
def history {r : ℝ → ℝ} (hr : Continuous r) : Dynamics State :=
  dynamics (calibrated r) (calibrated_regular r)
    (fun k _ => calibrated_self r k) (fun k _ => calibrated_comp r k)
    (fun k _ y => by
      simp only [calibrated,phased_apply]
      exact (phase_cont.comp (continuous_const.mul ((hr.comp continuous_snd).sub
        (hr.comp continuous_fst)))).smul (tower_times k y))

theorem history_apply {r : ℝ → ℝ} (hr : Continuous r) (a b : ℝ) (x : State) :
    (history hr).U a b x = flow r a b x := rfl

#print axioms calibrated_regular
#print axioms calibrated_self
#print axioms calibrated_comp
#print axioms flow
#print axioms flow_ae
#print axioms flow_self
#print axioms flow_comp
#print axioms history
#print axioms history_apply

end ADM.Gowdy.VolumeUV
