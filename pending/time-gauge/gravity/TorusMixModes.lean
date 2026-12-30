import TorusMixUnit
import TorusMixSupport
import TorusMixCompatibility

/-! # Explicit TT polarizations for every nonparallel pair -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Mix
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

open ScaleTT (waveRay₁ waveRay₂ waveRay₃ waveSites waveSum rayCosine)
open EinsteinVertex (wave₁ wave₂ wave₃ k₁ k₂ k₃ A₁ A₂ A₃)
open LatticeTT (TT tensor freq)
open LatticeShear (bending)
open LatticeCharge (idx)
open LatticeLift
open Response (Evolution window)

open TensorForm (Ray forward_ne)
open EinsteinVertex.Collinear (direction forward_sum)
open LatticeTT (Lattice)

variable {S T : Finset Site} {p q : Ray} {s r c : ℝ}

theorem normal₁ (p q : Ray) : dot (normal p q) (direction p.val) = 0 := by
  rw [dot_comm,normal,wedge_left]

theorem normal₂ (p q : Ray) : dot (normal p q) (direction q.val) = 0 := by
  rw [dot_comm,normal,wedge_right]

theorem normal₃ (p q : Ray) : dot (normal p q) (direction (together p q).val) = 0 := by
  rw [sum_direction,dot_add,normal₁,normal₂,add_zero]

theorem chosen₁ (p q : Ray) : TT p.val (chosen p q p) := chosen_tt (normal₁ p q)

theorem chosen₂ (p q : Ray) : TT q.val (chosen p q q) := chosen_tt (normal₂ p q)

theorem chosen₃ (p q : Ray) : TT (together p q).val (chosen p q (together p q)) :=
  chosen_tt (normal₃ p q)

def incident (p q : Ray) := cosineTensor p (chosen p q p) + cosineTensor q (chosen p q q)
def sensor (p q : Ray) := cosineTensor (together p q) (chosen p q (together p q))

theorem incident_trace (hi : Independent p q) :
    avg (bending (sensor p q) (incident p q)) = strength p q :=
  (channel hi.different (chosen₁ p q) (chosen₂ p q) (chosen₃ p q)).trans (strength_eq hi)

theorem chosen_unit (hi : Independent p q) {k : Ray}
    (hk : dot (normal p q) (direction k.val) = 0) :
    avg (pair (cosineTensor k (chosen p q k)) (cosineTensor k (chosen p q k))) = 1 := by
  rw [← LatticeLift.field_pair,cosineTensor,packT_tensor]
  exact LatticeTT.normalized (forward_ne k.property) (chosen_norm hi hk) _

theorem sensor_unit (hi : Independent p q) :
    avg (pair (sensor p q) (sensor p q)) = 1 := chosen_unit hi (normal₃ p q)

theorem incident_norm (hi : Independent p q) :
    avg (pair (incident p q) (incident p q)) = 2 := by
  have hz : avg (pair (cosineTensor p (chosen p q p)) (cosineTensor q (chosen p q q))) = 0 := by
    rw [← LatticeLift.field_pair,cosineTensor,cosineTensor,packT_tensor,packT_tensor]
    exact LatticeTT.pairing_other (fun e => hi.different (Subtype.ext e))
      (fun e => forward_ne (forward_sum p.property q.property) (add_eq_zero_iff_eq_neg.mpr e))
      _ _ _ _
  rw [incident,add_pair,pair_add,pair_add,map_add,map_add,map_add,
    chosen_unit hi (normal₁ p q),chosen_unit hi (normal₂ p q),
    pair_comm (cosineTensor q _),hz]
  norm_num

/-- The inputs contain only wave momenta. Both homogeneous parts vanish. -/
def incoming (hp : HasRay S p) (hq : HasRay S q) : Coord S :=
  (0,rayCosine p hp (chosen p q p) + rayCosine q hq (chosen p q q))

def outgoing (ht : HasRay T (together p q)) : Coord T :=
  (0,rayCosine (together p q) ht (chosen p q (together p q)))

theorem field_incoming (hp : HasRay S p) (hq : HasRay S q) :
    field (incoming hp hq) = incident p q := by
  rw [incoming,field_wave,LatticeChart.field_add,ScaleTT.field_rayCosine _ _ (chosen₁ p q),
    ScaleTT.field_rayCosine _ _ (chosen₂ p q)]
  rfl

theorem field_outgoing (ht : HasRay T (together p q)) :
    field (outgoing ht) = sensor p q := by
  rw [outgoing,field_wave,ScaleTT.field_rayCosine _ _ (chosen₃ p q)]
  rfl

theorem sensor_blind (hm : Skips S (together p q)) (x : Coord S) :
    avg (pair (sensor p q) (field x)) = 0 :=
  missing_field (together p q) hm _ _ _

theorem sensor_zero (hm : Skips S (together p q))
    (u : Chart S s c) (d : Input S) (z : Point) :
    avg (pair (sensor p q) (LatticeChart.shifted z (u.P d))) = 0 :=
  missing_translate u (together p q) hm (chosen₃ p q) _ d z

theorem sensor_contraction (h : S ⊆ T) (hp : HasRay S p) (hq : HasRay S q)
    (ht : HasRay T (together p q)) (hi : Independent p q) :
    avg (bending (field (outgoing ht)) (field (up h (incoming hp hq)))) = strength p q := by
  rw [up_field,field_incoming,field_outgoing,incident_trace hi]

#print axioms incident_norm
#print axioms sensor_unit
#print axioms incident_trace
#print axioms sensor_contraction
#print axioms sensor_zero
end ADM.Quantum.TorusModuli.Mix
