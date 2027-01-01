import SliceHorizonMinimax

/-! # A displacement bound reduces the attainable area to linear order -/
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
open Word

/-- Bound both running displacements, including the final one. -/
def Word.confined (R : ℝ) : Word → Prop
  | nil => 0 ≤ R
  | a r w => |r+w.x| ≤ R ∧ w.confined R
  | b r w => |r+w.y| ≤ R ∧ w.confined R

theorem Word.stays {w : Word} {R : ℝ} (h : confined R w) :
    |w.x| ≤ R ∧ |w.y| ≤ R := by
  induction w with
  | nil => simpa only [x,y,abs_zero,and_self] using (show 0 ≤ R from h)
  | a r w ih => exact ⟨h.1,(ih h.2).2⟩
  | b r w ih => exact ⟨(ih h.2).1,h.1⟩

def Word.oriented (w : Word) := 2*w.area-w.x*w.y

theorem Word.oriented_bound {w : Word} {R : ℝ} (h : confined R w) (hb : w.Bounded) :
    |w.oriented| ≤ w.length * R := by
  induction w with
  | nil => simp [oriented,x,y,area,length]
  | a r w ih =>
    rw [show (a r w).oriented = w.oriented + r*w.y by simp only [oriented,area,x,y]; ring,
      length,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (abs_add_le _ _).trans (add_le_add (ih h.2 hb.2) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb.1).trans (stays h.2).2
  | b r w ih =>
    rw [show (b r w).oriented = w.oriented - r*w.x by simp only [oriented,area,x,y]; ring,
      length,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (abs_sub _ _).trans (add_le_add (ih h.2 hb.2) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb.1).trans (stays h.2).1

theorem Closed.confined_bound {w v : Word} {R : ℝ} {n : ℕ} (h : Closed w v)
    (hw : w.confined R) (hv : v.confined R) (ha : w.length ≤ n) (hb : v.length ≤ n) :
    |w.area-v.area| ≤ n * R := by
  have hr := (abs_nonneg _).trans (stays hw).1
  have h₁ := (oriented_bound hw h.left).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hr)
  have h₂ := (oriented_bound hv h.right).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hr)
  have hd := (abs_sub w.oriented v.oriented).trans (add_le_add h₁ h₂)
  rw [oriented,oriented,h.endA,h.endB,sub_sub_sub_cancel_right,← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at hd
  linarith only [hd]
#print axioms Word.stays
#print axioms Word.oriented_bound
#print axioms Closed.confined_bound

end ADM.Slice.GraphFlux.ProperNormal.Horizon
