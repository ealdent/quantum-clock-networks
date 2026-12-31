import SliceHorizonSquare

/-! # Straight strings of elementary pulses -/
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
namespace Word

def row (r : ℝ) (w : Word) : ℕ → Word
  | 0 => w
  | k+1 => a r (row r w k)

def column (r : ℝ) (w : Word) : ℕ → Word
  | 0 => w
  | k+1 => b r (column r w k)

theorem row_formula (r : ℝ) (w : Word) (m : ℕ) :
    (row r w m).x = m*r + w.x ∧ (row r w m).y = w.y ∧
    (row r w m).area = m*r*w.y + w.area ∧ (row r w m).length = w.length + m ∧
    (row r w m).lo = w.lo ∧ (row r w m).hi = w.hi := by
  induction m with
  | zero => simp [row]
  | succ m ih =>
    rcases ih with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    simp only [row,x,y,area,length,lo,hi,h₁,h₂,h₃,h₄,h₅,h₆,Nat.cast_add,Nat.cast_one]
    constructor
    · ring
    exact ⟨trivial,by ring,rfl,trivial,trivial⟩

theorem column_formula (r : ℝ) (w : Word) (m : ℕ) :
    (column r w m).x = w.x ∧ (column r w m).y = m*r + w.y ∧
    (column r w m).area = w.area ∧ (column r w m).length = w.length + m := by
  induction m with
  | zero => simp [column]
  | succ m ih =>
    rcases ih with ⟨h₁,h₂,h₃,h₄⟩
    simp only [column,x,y,area,length,h₁,h₂,h₃,h₄,Nat.cast_add,Nat.cast_one]
    exact ⟨trivial,by ring,trivial,rfl⟩

theorem row_bounded {r : ℝ} {w : Word} (hr : |r| ≤ 1) (hw : w.Bounded) (m : ℕ) :
    (row r w m).Bounded := by
  induction m with
  | zero => exact hw
  | succ _ ih => exact ⟨hr,ih⟩

theorem column_bounded {r : ℝ} {w : Word} (hr : |r| ≤ 1) (hw : w.Bounded) (m : ℕ) :
    (column r w m).Bounded := by
  induction m with
  | zero => exact hw
  | succ _ ih => exact ⟨hr,ih⟩

end Word
#print axioms Word.row_formula
#print axioms Word.column_formula
#print axioms Word.row_bounded
#print axioms Word.column_bounded

end ADM.Slice.GraphFlux.ProperNormal.Horizon
