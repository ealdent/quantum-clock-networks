import TorusRateJoint

/-! # An analytic first-variation calculus for local density families -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Local
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TorusModuli.Hamilton.Force (density)
open LatticeLift LatticeReduced
open LatticeChart (Mat Family Cost Mcost)
open LatticeAtlas (Free)
open TorusLapse (Bounded lapse)
open TorusMetric
open TorusModuli.Hamilton (motion motion_eq)
open EinsteinKinetic (T size scaled_q size_mul size_cancel lie_size T_scale T_scaleR)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {a : State} {z : State → Q} {u v : State → R} {f g : State → L}

/-- Euler derivative with a spatial weight held fixed. -/
def adj (q : Q) (h : L) (w : R) := region.mom q (region.constant w * h)

theorem adj_pair (q : Q) (h : L) (w : R) (Y : Fields J) :
    pairing (adj q h w) Y = avg (w * region.velocity q h Y) := by
  simp only [adj,← Region.euler,Region.velocity_mul,Region.velocity_const,zero_mul,
    zero_add,Region.read_const]

theorem adj_ext {p r : Fields J} (h : ∀ Y : Fields J, pairing p Y = pairing r Y) : p = r := by
  apply sub_eq_zero.mp
  apply pairing_separates
  intro Y
  rw [map_sub,LinearMap.sub_apply,h,sub_self]

theorem adj_sum (q : Q) (h k : L) (w : R) :
    adj q (h+k) w = adj q h w + adj q k w := by
  apply adj_ext
  intro Y
  rw [map_add,LinearMap.add_apply,adj_pair,adj_pair,adj_pair,Region.velocity_add,
    mul_add,map_add]

theorem adj_mul (q : Q) (h k : L) (w : R) :
    adj q (h*k) w = adj q h (w * region.read q k) + adj q k (w * region.read q h) := by
  apply adj_ext
  intro Y
  rw [map_add,LinearMap.add_apply,adj_pair,adj_pair,adj_pair,Region.velocity_mul,← map_add]
  congr 1
  ring

theorem adj_d (q : Q) (h : L) (w : R) (i : I) :
    adj q (region.space.d i h) w = adj q h (-(chart.d i w)) := by
  apply adj_ext
  intro Y
  rw [adj_pair,adj_pair,Region.velocity_space,show -(chart.d i w) * region.velocity q h Y =
    -(chart.d i w * region.velocity q h Y) by ring,map_neg]
  have e := stokes i (w * region.velocity q h Y)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm _ (chart.d i w),map_add] at e
  exact eq_neg_of_add_eq_zero_left e

structure Regular (a : State) (z : State → Q) (f : State → L) : Prop where
  read : JointAt a (fun s => region.read (z s) (f s))
  adjoint : ∀ ⦃w : State → R⦄, JointAt a w → ∀ j, JointAt a (fun s => adj (z s) (f s) (w s) j)

#print axioms adj_mul
#print axioms adj_d

end ADM.Quantum.TorusAtlas.Local
