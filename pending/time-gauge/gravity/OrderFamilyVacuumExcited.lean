import OrderFamilyVacuum
import ShapeSector

/-! # Chern polynomials on the linear shape excitation

The specialization term remains null because multiplication acts componentwise,
preserves the tower and commutes with the leading operator at every lapse. -/
noncomputable section
namespace ADM.Quantum.Response.Order.Family
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

variable {B : Theory} {n l : ℤ} {p q : E}

theorem excited_theta (B : Theory) (P : Polynomial ℂ) :
    Preserves (excited B).space (thetaAction P) :=
  theta_preserves (U := tower invariantRatio) (fun _ h => tower_mult _ h) P

theorem Pure.excited_theta (h : Pure (excited B) n l p) (P : Polynomial ℂ) :
    Pure (excited B) n l (act (thetaAction P) p) :=
  ⟨Family.excited_theta B P h.mem,fun j => theta_joint P (h.atIndex j)⟩

theorem Block.excited_theta (h : Block (excited B) n p) (P : Polynomial ℂ) :
    Block (excited B) n (act (thetaAction P) p) := by
  refine h.split (M := fun q => Block (excited B) n (act (thetaAction P) q)) ?_ ?_ ?_
  · change Block (excited B) n (act (thetaAction P) 0)
    rw [map_zero]
    exact Block.zero
  · intro x y hx hy
    rw [map_add]
    exact hx.add hy
  · exact fun _ _ hp => (hp.excited_theta P).block

theorem theta_readout (P : Polynomial ℂ) {N : R}
    (e : readout (leading B) N p = view q) :
    readout (leading B) N (act (thetaAction P) p) = view (act (thetaAction P) q) := by
  funext j z
  have h : (limitNormal B.c B.m (N*sigma z) (p j)).val z = (q j).val z :=
    congrFun (congrFun e j) z
  change (limitNormal B.c B.m (N*sigma z) (thetaAction P (p j))).val z =
    (thetaAction P (q j)).val z
  rw [← Module.End.mul_apply,theta_limit,Module.End.mul_apply,theta_at,theta_at,h]

theorem excited_poly (B : Theory) (P : Polynomial ℂ) :
    Holds (excited B) 2 (act (thetaAction P) (insertion 1)) := by
  have b := ((excited_pure B 1).excited_theta P).block
  refine ⟨.term le_rfl ⟨b,fun j => theta_spatial P (insertion_spatial j)⟩,fun N => ?_⟩
  have e := b.leading N ((excited_block B N).excited_theta P)
    (theta_readout P (excited_leading B N))
  have h := e.add (Small.discard ((excited B).preserves_null
    (excited_theta B P) (excited_null B N)))
  rwa [sub_add_cancel,zero_add] at h

#print axioms excited_theta
#print axioms theta_readout
#print axioms excited_poly

end ADM.Quantum.Response.Order.Family
