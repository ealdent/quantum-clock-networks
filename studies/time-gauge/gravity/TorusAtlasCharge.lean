import TorusAtlasFrame
import TorusAtlasVacuum

/-! # Shear coordinates do not alter the exact residual translation equations -/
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

open LatticeAtlas (synthesize synthesis seriesCharge)
open TorusModuli (uniform_probe)
open LatticeCharge (angular)

theorem frame_flux (x p : Coord) (j : I) :
    avg (flux (frame x) (frame p) j) = avg (flux (synthesize x.2) (synthesize p.2) j) := by
  have left (P : Tensor R) : avg (flux (uniform x.1) P j) = 0 := by
    rw [flux_mean]
    simp [pair,dT,(uniform_probe x.1).constant]
  have right (q : Tensor R) : avg (flux q (uniform p.1) j) = 0 := by
    rw [flux_mean]
    simp only [pair,dT,TorusModuli.uniform,smul_mul_assoc,one_mul,map_sum,map_smul,stokes,
      smul_zero,Finset.sum_const_zero]
  rw [frame_apply,frame_apply,flux_left,map_add,left,zero_add,flux_right,map_add,right,zero_add]

variable (u : Atlas s c)

theorem Atlas.charge_sum (h : Ball s u.t d) (j : I) :
    HasSum (fun i : Site => (i.1.val j:ℝ) * angular i (coefficient d.2.1.2) (coefficient d.2.2.2))
      (u.charge d j) := by
  rw [Atlas.charge,u.X_eq h,u.K_eq h,frame_flux]
  exact (synthesis _).charge_sum (synthesis _) j

theorem Atlas.charge_eq (h : Ball s u.t d) :
    u.charge d = seriesCharge (coefficient d.2.1.2) (coefficient d.2.2.2) :=
  funext fun j => (u.charge_sum h j).tsum_eq.symm

theorem Atlas.vacuum_series (h : Ball s u.t d) :
    LatticeExact.Vacuum c (u.z d) (u.W d) ↔
      seriesCharge (coefficient d.2.1.2) (coefficient d.2.2.2) = 0 := by
  rw [u.vacuum_iff h,u.charge_eq h]

theorem Atlas.diagonal {r : ℝ} {x : Sequence} {a b : Hom} (h : Ball s u.t (r,(a,x),(b,x))) :
    LatticeExact.Vacuum c (u.z (r,(a,x),(b,x))) (u.W (r,(a,x),(b,x))) := by
  rw [u.vacuum_series h]
  funext j
  simp [seriesCharge,angular,mul_comm]

#print axioms Atlas.charge_sum
#print axioms Atlas.vacuum_series
#print axioms Atlas.diagonal
end ADM.Quantum.TorusAtlas
