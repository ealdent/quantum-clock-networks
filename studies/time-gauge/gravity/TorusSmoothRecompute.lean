import TorusSmoothSection

/-! # Identifying the modes of the actual finite Hamiltonian vector field -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Smooth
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
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

open Project (Rapid readout projection sectionTT piece)
open TensorForm (K K_ge_one K_pos)
open LatticeAtlas (site)
open TorusMetric
variable {s c t : ℝ} {d : State} {u : Atlas s c} {S : Finset Site}

open TorusModuli.Response (velocity_pair momentum_pair)
open Project (frame_wave frame_shear)
variable (b : Gauge u)

theorem lift_project_shear (S : Finset Site) (i : Fin 5) :
    liftCoord S (projectCoord S (shearUnit i)) = shearUnit i := by
  rw [project_shear]
  change ((Pi.single i 1 : Hom),LatticeAtlas.toSequence S 0) = _
  rw [map_zero]
  rfl

theorem retained_shear (h : Ball s u.t d) (i : Fin 5) (S : Finset Site) :
    (u.flow S (project S d)).2.1.1 i = u.velocity (cutoff S d) (shearUnit i) ∧
    (u.flow S (project S d)).2.2.1 i = u.force (cutoff S d) (shearUnit i) := by
  have a : includeFinite S (0,0,projectCoord S (shearUnit i)) = (0,0,shearUnit i) := by
    change ((0:ℝ),liftCoord S 0,liftCoord S (projectCoord S (shearUnit i))) = _
    rw [map_zero,lift_project_shear]
  have p : includeFinite S (0,projectCoord S (shearUnit i),0) = (0,shearUnit i,0) := by
    change ((0:ℝ),liftCoord S (projectCoord S (shearUnit i)),liftCoord S 0) = _
    rw [map_zero,lift_project_shear]
  have e := u.finite_H_apply (e:=project S d) (h.truncate S)
  constructor
  · rw [← test_shear (u.flow S (project S d)).2.1,Atlas.flow,velocity_pair,e,a]
    rfl
  rw [← test_shear (u.flow S (project S d)).2.2,Atlas.flow,momentum_pair,e,p]
  rfl

theorem speed_section (h : Ball s u.t d) (S : Finset Site) :
    TorusModuli.field (u.flow S (project S d)).2.1 = sectionField S (b.speed (cutoff S d)) := by
  apply field_section
  · intro i
    rw [(retained_shear h i S).1,← b.velocity (h.truncate S),frame_shear]
    rfl
  intro i a
  rw [(u.retained h i.val a i.property).1,← b.velocity (h.truncate S)]
  exact congrArg (fun A => avg (pair A (b.speed (cutoff S d)))) (frame_wave (idx i.val a))

theorem force_section (h : Ball s u.t d) (S : Finset Site) :
    TorusModuli.field (u.flow S (project S d)).2.2 =
      sectionField S (b.canonicalMomentum (cutoff S d)) := by
  apply field_section
  · intro i
    rw [(retained_shear h i S).2,← b.force_pair (h.truncate S),frame_shear,pair_comm]
    rfl
  intro i a
  rw [(u.retained h i.val a i.property).2,← b.force_pair (h.truncate S),pair_comm]
  exact congrArg (fun A => avg (pair A (b.canonicalMomentum (cutoff S d)))) (frame_wave (idx i.val a))

#print axioms retained_shear
#print axioms speed_section
#print axioms force_section
end ADM.Quantum.TorusAtlas.Smooth
