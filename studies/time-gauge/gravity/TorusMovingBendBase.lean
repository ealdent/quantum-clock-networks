import TorusMotionJoint

/-! # The two independent data points in the reduced kinetic comparison -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball frame)
open TorusAtlas.Local (JointAt)
open TorusAtlas.Complementary (mid)
open TorusLapse (Cap)
open Real (exp)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000

variable {s c ε : ℝ} {u : Atlas s c} {d z : Input}

def mass (b : Gauge u) (z : Input) : R := (-c/4:ℝ) • b.N z
def sigma (b : Gauge u) (z : Input) : R := (2*exp z.1*(-c/4):ℝ) • (1-mass b z)
def wind (b : Gauge u) (z : Input) : Vec R := (exp z.1*(-c/4):ℝ) • b.shift z

def displacement (d z : Input) : Tensor R := frame (d.2.1-z.2.1)

def mixed (b : Gauge u) (d z : Input) : Tensor R :=
  mass b z • bendDiff (u.core d) (u.core z) (mid (u.P d) (u.P z)) -
    sigma b z • displacement d z

def movingRest (b : Gauge u) (d z : Input) : ℝ :=
  avg (mass b z * restK (u.core d) (u.core z) (displacement d z) (u.P z))

theorem displacement_metric (hd : Ball s u.t d) (hz : Ball s u.t z) :
    (g (u.core d)).q = (g (u.core z)).q + displacement d z := by
  rw [u.metric,u.metric,u.X_eq hd,u.X_eq hz,displacement,map_sub]
  abel

theorem mixed_pair (b : Gauge u) (d z : Input) :
    let B := u.P d - u.P z
    pair (mixed b d z) B =
      mass b z * (diffK (u.core d) (u.core z) B B + 2 * diffK (u.core d) (u.core z) (u.P z) B)
        - sigma b z * pair (displacement d z) B := by
  intro B
  rw [mixed,sub_pair,scale_pair,scale_pair,pair_comm (bendDiff _ _ _),
    show mid (u.P d) (u.P z) = mid (u.P z + B) (u.P z) from by
      rw [show u.P z + B = u.P d from add_sub_cancel _ _],
    pair_bendDiff_mid]

#print axioms displacement_metric
#print axioms mixed_pair
end ADM.Quantum.Motion.Moving
