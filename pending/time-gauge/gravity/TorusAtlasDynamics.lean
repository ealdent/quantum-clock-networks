import TorusAtlasStrong

/-! # Physical rate spectra in the dual of the weighted TT inputs -/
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

open LatticeAtlas (site)
open TorusModuli.Response (velocity_pair momentum_pair)
variable {K : Set State} (u : Atlas s c)

theorem Atlas.section_test (h : Ball s u.t d) (S : Finset Site) (v : State) :
    fderiv ℝ (u.H ∘ cutoff S) d v =
      fderiv ℝ (u.finiteH S) (project S d) (project S v) := by
  rw [fderiv_comp d (u.analytic_H (h.truncate S)).differentiableAt
      (cutoff S).differentiableAt,(cutoff S).fderiv,
    u.finite_H_apply (e:=project S d) (h.truncate S)]
  rfl

theorem Atlas.velocity_strong (hk : IsCompact K) (hd : ∀ d ∈ K, Ball s u.t d) :
    Strong K (fun S d => LatticeChart.extend (u.flow S (project S d)).2.1.2)
      (fun d i => u.velocity d (modeUnit i)) := by
  refine strong_of_jets (u.H_jets hk hd) TorusAtlas.P (-4/c) ?_
  intro S d h i
  have e : project S (TorusAtlas.P (modeUnit i)) =
      (0,0,projectCoord S (modeUnit i)) := by
    change ((0:ℝ),projectCoord S 0,projectCoord S (modeUnit i)) = _
    rw [map_zero]
  rw [u.section_test (hd _ h),e]
  exact (test_wave (u.flow S (project S d)).2.1 (site i) i.2.2).symm.trans
    (velocity_pair _ _ _ _)

theorem Atlas.force_strong (hk : IsCompact K) (hd : ∀ d ∈ K, Ball s u.t d) :
    Strong K (fun S d => LatticeChart.extend (u.flow S (project S d)).2.2.2)
      (fun d i => u.force d (modeUnit i)) := by
  refine strong_of_jets (u.H_jets hk hd) TorusAtlas.X (-(-4/c)) ?_
  intro S d h i
  have e : project S (TorusAtlas.X (modeUnit i)) =
      (0,projectCoord S (modeUnit i),0) := by
    change ((0:ℝ),projectCoord S (modeUnit i),projectCoord S 0) = _
    rw [map_zero]
  rw [u.section_test (hd _ h),e]
  exact (test_wave (u.flow S (project S d)).2.2 (site i) i.2.2).symm.trans
    (momentum_pair _ _ _ _)

#print axioms Atlas.velocity_strong
#print axioms Atlas.force_strong
end ADM.Quantum.TorusAtlas
