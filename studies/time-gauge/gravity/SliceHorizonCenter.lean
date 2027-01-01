import SliceHorizonLength

/-! # Charged endpoints and bounded displacement excursions -/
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
theorem Word.crossing (w v : Word) (h : w.y = v.y) :
    2 * (max w.hi v.hi - min w.lo v.lo) ≤ w.travelB + v.travelB := by
  have hw := w.extremes
  have hv := v.extremes
  have ha := w.travel.2.1
  have hb := v.travel.2.1
  rw [h] at ha hw
  rcases max_choice w.hi v.hi with hp|hp <;> rcases min_choice w.lo v.lo with hq|hq <;>
    rw [hp,hq] <;> linarith [hw.1,hw.2.1,hw.2.2,hv.1,hv.2.1,hv.2.2]

/-- Changing the zero of the reference displacement subtracts the
    endpoint term. A bound on every intermediate excursion now suffices. -/
theorem Word.centered (w : Word) {r a : ℝ} (hl : a-r ≤ w.lo) (hh : w.hi ≤ a+r) :
    |w.area - w.x*a| ≤ w.travelA * r := by
  induction w with
  | nil => simp [area,x,travelA]
  | b t w ih =>
    rw [lo] at hl
    rw [hi] at hh
    exact ih (hl.trans (min_le_left _ _)) ((le_max_left _ _).trans hh)
  | a t w ih =>
    rw [lo] at hl
    rw [hi] at hh
    have hb : |w.y-a| ≤ r := by
      rw [abs_le]
      constructor <;> linarith [w.travel.2.2.1,w.travel.2.2.2]
    rw [x,area,travelA,show t*w.y+w.area-(t+w.x)*a =
      t*(w.y-a)+(w.area-w.x*a) by ring,add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih hl hh))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
#print axioms Word.crossing
#print axioms Word.centered

end ADM.Slice.GraphFlux.ProperNormal.Horizon
