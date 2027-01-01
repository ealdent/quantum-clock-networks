import TorusHamiltonDerivative

/-! # The only residual shift in the projected dynamics is translation by its spatial mean -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Hamilton
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open EinsteinKinetic (MatJet)
open LatticeShear (generator)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000


open LatticeChart (rotationVelocity moment_coord_sum coordinate_sum)
variable {S : Finset Site} {d : Input S}

def axis (j : I) (x : Coord S) : Coord S := (0,rotationVelocity j x.2)

def transport (X : Vec R) (x : Coord S) := ∑ j, avg (X j) • axis j x

theorem transport_pair (X : Vec R) (v x : Coord S) :
    coordPair (transport X v) x = ∑ j, avg (X j) * coordPair (axis j v) x := by
  simp only [transport,coordPair,coordinate_sum,Prod.fst_sum,Prod.snd_sum,
    Finset.sum_apply,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum,mul_add,← Finset.sum_add_distrib,mul_assoc,
    axis,Pi.zero_apply,mul_zero,zero_mul,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_comm]

theorem axis_derivative (j : I) (x p : Coord S) :
    HasDerivAt (fun t => moment (line d x p t) j)
      (coordPair p (axis j d.2.1) - coordPair (axis j d.2.2) x) 0 := by
  simp only [moment,moment_coord_sum,waves_apply,line,Prod.snd_add,Prod.fst_add,
    Prod.smul_snd,Prod.smul_fst,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    coordPair,axis,coordinate_sum,Pi.zero_apply,mul_zero,zero_mul,
    Finset.sum_const_zero,zero_add,← Finset.sum_sub_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have ha (a b : ℝ) := ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a
  convert (((ha (d.2.1.2 i 0) (x.2 i 0)).mul (ha (d.2.2.2 i 1) (p.2 i 1))).sub
    ((ha (d.2.1.2 i 1) (x.2 i 1)).mul (ha (d.2.2.2 i 0) (p.2 i 0)))).const_mul
      (i.val.1.val j : ℝ) using 1
  simp [rotationVelocity]
  ring

theorem shift_derivative (X : Vec R) (x p : Coord S) :
    HasDerivAt (fun t => shift X (line d x p t))
      (coordPair p (transport X d.2.1) - coordPair (transport X d.2.2) x) 0 := by
  rw [← field_pair,pair_comm,field_pair,transport_pair,transport_pair,
    ← Finset.sum_sub_distrib]
  refine HasDerivAt.fun_sum fun j _ => ?_
  rw [← mul_sub,← field_pair,pair_comm,field_pair]
  exact (axis_derivative j x p).const_mul _

#print axioms axis_derivative
#print axioms shift_derivative

end ADM.Quantum.TorusModuli.Hamilton
