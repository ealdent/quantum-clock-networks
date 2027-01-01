import GowdyVolumeUVLocalBase
import GowdyVolumeUVDense

/-! # Joint continuity of the exact single-mode evolution -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

theorem localOp_ray_continuous (z : Labels) :
    Continuous (fun p : ℝ × ℝ × ℝ => localOp p.1 p.2.1 p.2.2 (ray z)) := by
  simp only [localOp_ray]
  exact ray_continuous.comp (labelStep_joint.comp (continuous_id.prodMk continuous_const))

theorem localOp_continuous (x : Oscillator) :
    Continuous (fun p : ℝ × ℝ × ℝ => localOp p.1 p.2.1 p.2.2 x) :=
  ray_strong (A := fun p : ℝ × ℝ × ℝ => localOp p.1 p.2.1 p.2.2) localOp_ray_continuous x

theorem localOp_joint :
    Continuous (fun p : (ℝ × ℝ × ℝ) × Oscillator =>
      localOp p.1.1 p.1.2.1 p.1.2.2 p.2) :=
  ray_joint (A := fun p : ℝ × ℝ × ℝ => localOp p.1 p.2.1 p.2.2) localOp_ray_continuous

theorem tendsto_localOp {ι : Type*} {l : Filter ι}
    {w a b : ι → ℝ} {W A B : ℝ} {x : ι → Oscillator} {X : Oscillator}
    (hw : Tendsto w l (𝓝 W)) (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B))
    (hx : Tendsto x l (𝓝 X)) :
    Tendsto (fun i => localOp (w i) (a i) (b i) (x i)) l (𝓝 (localOp W A B X)) := by
  have h := (localOp_joint.tendsto ((W,A,B),X)).comp ((hw.prodMk_nhds (ha.prodMk_nhds hb)).prodMk_nhds hx)
  exact h

#print axioms localOp_ray_continuous
#print axioms localOp_continuous
#print axioms localOp_joint
#print axioms tendsto_localOp

end ADM.Gowdy.VolumeUV
