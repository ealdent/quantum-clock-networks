import SliceHorizonCenter

/-! # Sharp area bound for any two balanced pulse sequences -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal.Horizon
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
open HJ.Flow
open Tidal.Fock (Space ground embed ground_norm)
variable {c d t u z ε e : ℝ}
structure Closed (w v : Word) : Prop where
  endA : w.x = v.x
  endB : w.y = v.y
  left : w.Bounded
  right : v.Bounded

variable {w v : Word} {n : ℕ}

theorem Closed.excursion (hw : Closed w v) {r a : ℝ}
    (hl : a-r ≤ w.lo) (hh : w.hi ≤ a+r) (hl' : a-r ≤ v.lo) (hh' : v.hi ≤ a+r) :
    |w.area-v.area| ≤ (w.travelA + v.travelA)*r := by
  rw [← sub_sub_sub_cancel_right w.area v.area (w.x*a),hw.endA,add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ (v.centered hl' hh'))
  rw [← hw.endA]
  exact w.centered hl hh

theorem Closed.travel_bound (hw : Closed w v) :
    4 * |w.area-v.area| ≤ (w.travelA + v.travelA) * (w.travelB + v.travelB) := by
  let l := min w.lo v.lo
  let h := max w.hi v.hi
  have he := hw.excursion (r:=(h-l)/2) (a:=(l+h)/2)
    (by linarith [show l ≤ w.lo from min_le_left _ _])
    (by linarith [show w.hi ≤ h from le_max_left _ _])
    (by linarith [show l ≤ v.lo from min_le_right _ _])
    (by linarith [show v.hi ≤ h from le_max_right _ _])
  have hv : 2*(h-l) ≤ w.travelB + v.travelB := w.crossing v hw.endB
  linarith only [he,mul_le_mul_of_nonneg_left hv (add_nonneg w.travel.1 v.travel.1)]

theorem Closed.square (hw : Closed w v) (ha : w.length ≤ n) (hb : v.length ≤ n) :
    4 * |w.area-v.area| ≤ (n:ℝ)^2 := by
  refine hw.travel_bound.trans ?_
  have h₁ := hw.left.total.trans (Nat.cast_le.mpr ha)
  have h₂ := hw.right.total.trans (Nat.cast_le.mpr hb)
  have hp : w.travelA + v.travelA + (w.travelB + v.travelB) ≤ 2*n := by linarith
  have hq : 0 ≤ w.travelA + v.travelA + (w.travelB + v.travelB) :=
    add_nonneg (add_nonneg w.travel.1 v.travel.1)
      (add_nonneg ((abs_nonneg _).trans w.travel.2.1) ((abs_nonneg _).trans v.travel.2.1))
  linarith only [pow_le_pow_left₀ hq hp 2,
    sq_nonneg (w.travelA + v.travelA - (w.travelB + v.travelB))]
#print axioms Closed.excursion
#print axioms Closed.travel_bound
#print axioms Closed.square

end ADM.Slice.GraphFlux.ProperNormal.Horizon
