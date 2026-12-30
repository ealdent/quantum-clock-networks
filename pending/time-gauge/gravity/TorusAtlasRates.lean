import TorusAtlasUnits

/-! # Simultaneous velocity and force limits at fixed physical indices -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

variable (u : Atlas s c)

theorem Atlas.wave_limit (h : Ball s u.t d) (i : Site) (b : Fin 2) :
    Tendsto (fun S => LatticeChart.extend (u.flow S (project S d)).2.1.2 (idx i b)) atTop
      (𝓝 (u.velocity d (wave i b))) ∧
    Tendsto (fun S => LatticeChart.extend (u.flow S (project S d)).2.2.2 (idx i b)) atTop
      (𝓝 (u.force d (wave i b))) := by
  constructor
  · simpa only [test_wave] using u.velocity_limit h (wave i b)
  · simpa only [test_wave] using u.force_limit h (wave i b)

theorem Atlas.shear_limit (h : Ball s u.t d) (i : Fin 5) :
    Tendsto (fun S => (u.flow S (project S d)).2.1.1 i) atTop
      (𝓝 (u.velocity d (shearUnit i))) ∧
    Tendsto (fun S => (u.flow S (project S d)).2.2.1 i) atTop
      (𝓝 (u.force d (shearUnit i))) := by
  constructor
  · simpa only [test_shear] using u.velocity_limit h (shearUnit i)
  · simpa only [test_shear] using u.force_limit h (shearUnit i)

theorem lift_project_wave {S : Finset Site} {i : Site} (hi : i ∈ S) (b : Fin 2) :
    liftCoord S (projectCoord S (wave i b)) = wave i b := by
  refine Prod.ext rfl ?_
  change keep S (tone i b) = tone i b
  ext j
  rw [keep_apply,tone_apply]
  split
  · rfl
  · rename_i hj
    have hn : j ≠ idx i b := by rintro rfl; exact hj hi
    exact (if_neg hn).symm

theorem lift_wave {S : Finset Site} {i : Site} (hi : i ∈ S) (b : Fin 2) :
    liftCoord S (0,LatticeChart.unitCoord ⟨i,hi⟩ b) = wave i b := by
  rw [← project_wave hi b,lift_project_wave hi]

theorem Atlas.retained (h : Ball s u.t d) (i : Site) (b : Fin 2) {S : Finset Site}
    (hi : i ∈ S) :
    (u.flow S (project S d)).2.1.2 ⟨i,hi⟩ b = u.velocity (cutoff S d) (wave i b) ∧
    (u.flow S (project S d)).2.2.2 ⟨i,hi⟩ b = u.force (cutoff S d) (wave i b) := by
  have hL := lift_project_wave hi b
  have a : includeFinite S (0,0,projectCoord S (wave i b)) = (0,0,wave i b) := by
    change ((0:ℝ),liftCoord S 0,liftCoord S (projectCoord S (wave i b))) = _
    rw [map_zero,hL]
  have b' : includeFinite S (0,projectCoord S (wave i b),0) = (0,wave i b,0) := by
    change ((0:ℝ),liftCoord S (projectCoord S (wave i b)),liftCoord S 0) = _
    rw [map_zero,hL]
  have e := u.finite_H_apply (e:=project S d) (h.truncate S)
  constructor
  · rw [← LatticeChart.extend_at (u.flow S (project S d)).2.1.2 i hi b,
      ← test_wave (u.flow S (project S d)).2.1,Atlas.flow,
      TorusModuli.Response.velocity_pair,e,a]
    rfl
  · rw [← LatticeChart.extend_at (u.flow S (project S d)).2.2.2 i hi b,
      ← test_wave (u.flow S (project S d)).2.2,Atlas.flow,
      TorusModuli.Response.momentum_pair,e,b']
    rfl

#print axioms Atlas.wave_limit
#print axioms Atlas.shear_limit
#print axioms Atlas.retained
end ADM.Quantum.TorusAtlas
