import TorusClipProject

/-! # Smoothness of the finite clipped profile in physical coordinates -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Filter Set
open LatticeCharge (Site idx)
open TorusModuli (Input)
open LatticeAtlas (envelope envelope_pos)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

private theorem single_smooth (a : ℝ) : ContDiff ℝ 2 (single a) := by
  have h : ContDiff ℝ 2 (fun x : ℝ => x^2 / a^2) := (contDiff_id.pow 2).div_const _
  exact (((factor_smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).comp h).mul contDiff_id)

private theorem compress_smooth (a : ℝ) (i : Site) : ContDiff ℝ 2 (compress a i) := by
  have h : ContDiff ℝ 2 (fun v : Plane => sqLength (normalize i v) / a^2) := by
    unfold sqLength normalize
    fun_prop
  exact ((factor_smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).comp h).smul contDiff_id

private theorem localCoord_smooth (a : ℝ) (S : Finset Site) :
    ContDiff ℝ 2 (localCoord (S := S) a) := by
  have h : ContDiff ℝ 2 (fun v : TorusModuli.Hom => fun i => single a (v i)) :=
    contDiff_pi.mpr fun i => (single_smooth a).comp (contDiff_apply ℝ ℝ i)
  have g : ContDiff ℝ 2 (fun v : LatticeChart.Coord S =>
      fun i : ↥S => compress a i.val (v i)) :=
    contDiff_pi.mpr fun i => (compress_smooth a i.val).comp (contDiff_apply ℝ Plane i)
  exact h.prodMap g

/-- Smoothness includes the zero-radius convention for division by zero. -/
theorem restrict_smooth (a : ℝ) (S : Finset Site) :
    ContDiff ℝ 2 (restrict (S := S) a) :=
  contDiff_id.prodMap ((localCoord_smooth a S).prodMap (localCoord_smooth a S))

#print axioms restrict_smooth

end ADM.Quantum.TorusAtlas.Clip
