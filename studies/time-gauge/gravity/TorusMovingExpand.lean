import TorusMovingPressure

/-! # Exact second order structure of the reduced energy -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Gauge Ball Coord frame)
open TorusLapse (Cap)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a ε η δ C K : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {X P B F : Tensor R} {f : R}

def linearQ (b : Gauge u) (z : Input) (X : Tensor R) :=
  mass b z * pair (slopeK (u.core z) (u.P z)) X - sigma b z * pair X (u.P z) +
    pair (u.P z) (lie chart (wind b z) X)

def coefficient (b : Gauge u) (z : Input) := mass b z * (g (u.core z)).w

theorem pressure_diff (b : Gauge u) (hd : Ball s u.t d) (hz : Ball s u.t z) :
    let X := displacement d z
    let B := momentum u d z
    pressure b d z - pressure b z z =
      pair B (testP b z) + linearQ b z X - mass b z * (rho (u.core d) - rho (u.core z)) +
      coefficient b z * kin (g (u.core z)).q B B +
      pair (mixed b d z) B + mass b z * restK (u.core d) (u.core z) X (u.P z) +
      pair B (lie chart (wind b z) X) := by
  dsimp only
  have h := mixed_pair b d z
  change pair (mixed b d z) (momentum u d z) = _ at h
  have he : u.P d = u.P z + momentum u d z := (add_sub_cancel _ _).symm
  rw [h]
  change _ = pair (momentum u d z) _ + _ - _ + _ +
    (mass b z * (diffK (u.core d) (u.core z) (momentum u d z) (momentum u d z) +
      2 * diffK (u.core d) (u.core z) (u.P z) (momentum u d z)) -
      sigma b z * pair (displacement d z) (momentum u d z)) + _ + _
  rw [pressure,pressure,density,density,he,kappa_sum,displacement_metric hd hz,
    TorusLapse.lie_add,testP]
  simp only [linearQ,restK,diffK,add_pair,pair_add,pair_sub,pair_mul,
    kappa_bend, pair_comm (momentum u d z) (g (u.core z)).q]
  rw [coefficient,show (mass b z * (g (u.core z)).w) *
    kin (g (u.core z)).q (momentum u d z) (momentum u d z) =
      mass b z * kappa (u.core z) (momentum u d z) (momentum u d z) from mul_assoc _ _ _]
  ring

#print axioms pressure_diff

end ADM.Quantum.Motion.Moving
