import GowdyVolumeUVFieldMean

/-! # Joint continuity of a single field readout -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
open Filter
open scoped Topology
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

theorem gate_joint : Continuous (fun p : ℝ × Oscillator => gate p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × Oscillator => (2 * Real.exp (-p.1), p.2)) :=
    (continuous_const.mul continuous_fst.neg.rexp).prodMk continuous_snd
  simpa only [Function.comp_def, gate] using push_joint.comp hc

theorem site_continuous (n : ℕ) (x : Radiation) :
    Continuous (fun b : ℝ => site b n x) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  refine Product.tendsto_of_ket ground (fun t => site t n) (site b n) ?_ x
  intro f
  simp only [site, Product.one, ← Product.slot_self f n, Product.site_slot]
  exact ((Product.slot f n).continuous.comp
    (gate_joint.comp (continuous_id.prodMk continuous_const))).tendsto b

theorem observable_joint (n : ℕ) :
    Continuous (fun p : ℝ × State => observable p.1 n p.2) := by
  simp only [observable, VolumeUVDirect.constLift_eq_lift]
  exact ArealFree.lift_joint (fun b => site b n) (site_continuous n)

#print axioms gate_joint
#print axioms site_continuous
#print axioms observable_joint

end ADM.Gowdy.VolumeUV.Field
