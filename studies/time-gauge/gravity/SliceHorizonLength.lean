import SliceHorizonWord

/-! # Exact bounds on excursions of the reference pulse -/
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
theorem Word.travel (w : Word) :
    0 ≤ w.travelA ∧ |w.y| ≤ w.travelB ∧ w.lo ≤ w.y ∧ w.y ≤ w.hi := by
  induction w with
  | nil => simp [travelA,travelB,y,lo,hi]
  | a r w ih =>
    simp only [travelA,travelB,y,lo,hi]
    exact ⟨add_nonneg (abs_nonneg r) ih.1,ih.2⟩
  | b r w ih =>
    simp only [travelA,travelB,y,lo,hi]
    exact ⟨ih.1,(abs_add_le _ _).trans (add_le_add le_rfl ih.2.1),
      min_le_right _ _,le_max_right _ _⟩

theorem Word.Bounded.total {w : Word} (h : w.Bounded) :
    w.travelA + w.travelB ≤ w.length := by
  induction w with
  | nil => simp [travelA,travelB,length]
  | a r w ih =>
    rw [Bounded] at h
    simp only [length,travelA,travelB,Nat.cast_add,Nat.cast_one]
    linarith only [h.1,ih h.2]
  | b r w ih =>
    rw [Bounded] at h
    simp only [length,travelA,travelB,Nat.cast_add,Nat.cast_one]
    linarith only [h.1,ih h.2]

theorem Word.extremes (w : Word) :
    2*w.hi ≤ w.travelB + w.y ∧ -2*w.lo ≤ w.travelB - w.y ∧
    2*(w.hi-w.lo) ≤ w.travelB + |w.y| := by
  induction w with
  | nil => simp [lo,hi,travelB,y]
  | a _ w ih => exact ih
  | b r w ih =>
    obtain ⟨ha,hb,hw⟩ := ih
    have hu := (abs_le.mp w.travel.2.1).2
    have hv := (abs_le.mp w.travel.2.1).1
    have hr := le_abs_self r
    have hn := neg_le_abs r
    simp only [lo,hi,travelB,y]
    have hl := (abs_add_le (r+w.y) (-r))
    rw [add_comm r,add_neg_cancel_right,abs_neg,add_comm w.y r] at hl
    have he := le_abs_self (r+w.y)
    have hf := neg_le_abs (r+w.y)
    rcases max_choice w.hi (r+w.y) with hp|hp <;>
      rcases min_choice w.lo (r+w.y) with hq|hq <;>
      rw [hp,hq] <;> refine ⟨?_,?_,?_⟩ <;> linarith
#print axioms Word.travel
#print axioms Word.Bounded.total
#print axioms Word.extremes

end ADM.Slice.GraphFlux.ProperNormal.Horizon
