import TorusHamiltonIdentity

/-! # The timelike constraint and a flat-slice no-freezing identity -/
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


open LatticeGauge (strain trace_strain jac energy orthogonal normSq cross expand)
open EinsteinKinetic (T avg_T avg_T_sq)
def dewitt (A : Tensor R) : R := pair A A - (pair delta A)^2

theorem dewitt_scale (f : R) (A : Tensor R) :
    dewitt (f • A) = f^2 * dewitt A := by
  rw [dewitt,dewitt,scale_pair,pair_mul,pair_mul]
  ring

def normal (A : Tensor R) : Tensor R := (2:R) • A - pair delta A • delta

theorem norm_normal (A : Tensor R) :
    dewitt (normal A) = 4 * kin delta A A := by
  simp only [dewitt,normal,sub_pair,scale_pair,pair_mul,pair_sub,LatticeChart.delta_trace,
    pair_comm A delta,kin,delta_both]
  apply eval_ext
  intro x
  simp only [map_mul,map_sub,map_ofNat,map_pow,show eval x (half R) = 1/2 from rfl]
  ring

theorem tangential {A : Tensor R} (ha : Transverse A) (X : Vec R) :
    avg (dewitt (A - strain X)) =
      avg (pair A A) + avg (pair (LatticeGauge.jac X - transpose (LatticeGauge.jac X)) (LatticeGauge.jac X - transpose (LatticeGauge.jac X))) := by
  rw [dewitt,expand,pair_sub,ha.trace,zero_sub,trace_strain,
    show (-(2 * chart.div X))^2 = (2 * chart.div X)^2 by ring,expand (LatticeGauge.jac X),
    pair_transpose (transpose (LatticeGauge.jac X)),transpose_transpose]
  rw [show (2 * chart.div X)^2 = 2 * (2 * (chart.div X)^2) by ring]
  simp only [two_mul,map_sub,map_add,orthogonal ha,LatticeGauge.cross,energy]
  ring

#print axioms norm_normal
#print axioms tangential

end ADM.Quantum.TorusModuli.Hamilton
