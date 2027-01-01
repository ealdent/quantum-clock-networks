import GowdyVolumeUVFlowBase
import GowdyVolumeUVShearTower

/-! # The sheared chart and its geometric detector on momentum wave packets -/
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

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}

theorem chart_regular (b : ℝ) : VolumeUVDirect.Regular (fun k => chart k b) :=
  fun _ _ x => ((chart_joint x).comp (continuous_id.prodMk (continuous_const : Continuous (fun _ : ℝ => b)))).continuousAt

def frame (b : ℝ) : Op State := direct (fun k => chart k b) (chart_regular b)

theorem frame_ae (b : ℝ) (x : State) :
    ∀ᵐ k : ℝ, frame b x k = chart k b (x k) := direct_ae (chart_regular b) x

theorem frame_symm_ae (b : ℝ) (x : State) :
    ∀ᵐ k : ℝ, (frame b).symm x k = (chart k b).symm (x k) := by
  rw [frame,direct_symm]
  exact direct_ae (chart_regular b).symm x

theorem chart_time (k : ℝ) (x : Radiation) : Continuous (fun b => chart k b x) := by
  have h := (chart_joint x).comp (show Continuous (fun b : ℝ => (k,b)) by fun_prop)
  exact h

theorem frame_joint : Continuous (fun p : ℝ × State => frame p.1 p.2) := by
  have h := VolumeUVDirect.direct_joint (U := fun b k : ℝ => chart k b) chart_regular
    (fun k _ => chart_time k)
  unfold frame
  exact h

theorem frame_symm_joint : Continuous (fun p : ℝ × State => (frame p.1).symm p.2) := by
  have ht : ∀ k : ℝ, k ≠ 0 → ∀ x : Radiation, Continuous (fun b => (chart k b).symm x) := by
    intro k _ x
    simp only [chart_symm]
    exact chart_time (-k) x
  have h := VolumeUVDirect.direct_joint (U := fun b k : ℝ => (chart k b).symm)
    (fun b => (chart_regular b).symm) ht
  simp only [frame,direct_symm]
  exact h

theorem conjugated_joint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : ℝ → Op E) (U : ℝ → ℝ → Op E)
    (hT : Continuous (fun p : ℝ × E => T p.1 p.2))
    (hS : Continuous (fun p : ℝ × E => (T p.1).symm p.2))
    (hU : Continuous (fun p : ℝ × ℝ × E => U p.1 p.2.1 p.2.2)) :
    Continuous (fun p : ℝ × ℝ × E => T p.2.1 (U p.1 p.2.1 ((T p.1).symm p.2.2))) := by
  have h := hS.comp (show Continuous (fun p : ℝ × ℝ × E => (p.1,p.2.2)) by fun_prop)
  have h1 := (show Continuous (fun p : ℝ × ℝ × E => p.1) by fun_prop)
  have h2 := (show Continuous (fun p : ℝ × ℝ × E => p.2.1) by fun_prop)
  exact hT.comp (h2.prodMk (hU.comp (h1.prodMk (h2.prodMk h))))

def inFrame (r : ℝ → ℝ) (a b : ℝ) : Op State :=
  ((frame a).symm.trans (flow r a b)).trans (frame b)

theorem inFrame_apply (r : ℝ → ℝ) (a b : ℝ) (x : State) :
    inFrame r a b x = frame b (flow r a b ((frame a).symm x)) := rfl

theorem inFrame_ae (r : ℝ → ℝ) (a b : ℝ) (x : State) :
    ∀ᵐ k : ℝ, inFrame r a b x k =
      phase (k * (r b - r a)) • smoothTower k a b (x k) := by
  rw [inFrame_apply]
  filter_upwards [frame_ae b (flow r a b ((frame a).symm x)),
    flow_ae r a b ((frame a).symm x),frame_symm_ae a x] with k hk hf hx
  rw [hk,hf,hx,map_smul,smoothTower_apply]

theorem inFrame_self (r : ℝ → ℝ) (a : ℝ) (x : State) : inFrame r a a x = x := by
  rw [inFrame_apply,flow_self,LinearIsometryEquiv.apply_symm_apply]

theorem inFrame_comp (r : ℝ → ℝ) (a b c : ℝ) (x : State) :
    inFrame r b c (inFrame r a b x) = inFrame r a c x := by
  rw [inFrame_apply,inFrame_apply,inFrame_apply,LinearIsometryEquiv.symm_apply_apply,flow_comp]

def inFrameHistory (hr : Continuous r) : Dynamics State where
  U := inFrame r
  self := inFrame_self r
  comp := inFrame_comp r
  joint := by
    have hu := (history hr).joint
    simp only [history_apply] at hu
    have h := conjugated_joint frame (flow r) frame_joint frame_symm_joint hu
    simp only [inFrame_apply]
    exact h

/-- Read the original scale coordinate in the time-dependent canonical frame. -/
def geo (b : ℝ) (x : State) (c : ℝ) : ℝ := cdf ((frame b).symm x) c

theorem geo_apply (r : ℝ → ℝ) (a b : ℝ) (x : State) (c : ℝ) :
    geo b (inFrame r a b x) c = cdf (flow r a b ((frame a).symm x)) c := by
  rw [geo,inFrame_apply,LinearIsometryEquiv.symm_apply_apply]

theorem geo_transport (r : ℝ → ℝ) (a b : ℝ) (x : State) (c : ℝ) :
    geo b (inFrame r a b (frame a x)) c = cdf (flow r a b x) c := by
  rw [geo_apply,LinearIsometryEquiv.symm_apply_apply]

#print axioms chart_regular
#print axioms frame
#print axioms frame_ae
#print axioms frame_symm_ae
#print axioms chart_time
#print axioms conjugated_joint
#print axioms frame_joint
#print axioms frame_symm_joint
#print axioms inFrame
#print axioms inFrame_ae
#print axioms inFrame_self
#print axioms inFrame_comp
#print axioms inFrameHistory
#print axioms geo
#print axioms geo_apply
#print axioms geo_transport

end ADM.Gowdy.VolumeUV
