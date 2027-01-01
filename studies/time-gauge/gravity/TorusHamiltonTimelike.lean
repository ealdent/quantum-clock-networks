import TorusHamiltonLapse

/-! # Exact timelike identity excludes every frozen log scale with nonzero lapse -/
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

variable {S : Finset Site} {s c : ℝ} (u : Chart S s c) {d : Input S}

open Response (metricRate)
open EinsteinKinetic (avg_T)
open LatticeGauge (normSq square)
variable {r : ℝ} {p : Coord S} {w : Input S} {N : R} {X : Vec R}

/-- Neither a smallness estimate on the momentum nor a condition on the
sign of the lapse is required. The constraint supplies the uniform gap. -/
theorem timelike (hd : Inside s u.t ((r,0,p) : Input S))
    (hm : metricRate u (r,0,p) N X = u.tangent (r,0,p) w) :
    3/2*c^2 * avg (N^2) + avg (pair (field w.2.1) (field w.2.1)) +
      avg (pair (curl X) (curl X)) = 24*w.1^2 := by
  have h := congrArg avg (normal_energy u hd N)
  rw [match_flat u hd hm,Hamilton.split (field_trig _),avg_T] at h
  linarith

theorem lapse_bound (hd : Inside s u.t ((r,0,p) : Input S))
    (hm : metricRate u (r,0,p) N X = u.tangent (r,0,p) w) :
    c^2 * avg (N^2) ≤ 16*w.1^2 := by
  linarith [timelike u hd hm,normSq (field w.2.1),normSq (curl X)]

theorem unfrozen (hd : Inside s u.t ((r,0,p) : Input S))
    (hm : metricRate u (r,0,p) N X = u.tangent (r,0,p) w) (hn : N ≠ 0) :
    w.1 ≠ 0 := by
  intro he
  have h := lapse_bound u hd hm
  rw [he,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
  apply hn
  apply avg_square
  rw [← sq]
  exact le_antisymm (nonpos_of_mul_nonpos_right h (sq_pos_of_ne_zero u.branch)) (square N)

#print axioms timelike
#print axioms lapse_bound
#print axioms unfrozen

end ADM.Quantum.TorusModuli.Hamilton
