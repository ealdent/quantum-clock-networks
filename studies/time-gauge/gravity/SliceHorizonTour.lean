import SliceHorizonRestore

/-! # Four strings per path attain the sharp return bound -/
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

def tour (m : ℕ) (r : ℝ) := column (-1) (row (-r) (column 1 (row r nil m) m) m) m

theorem tour_cost {r : ℝ} (hr : |r| ≤ 1) (m : ℕ) :
    Loop (tour m r) ∧ (tour m r).length = 4*m ∧ (tour m r).area = -(m:ℝ)^2 * r := by
  have h₁ : |(1:ℝ)| ≤ 1 := by simp
  have h₂ : |(-1:ℝ)| ≤ 1 := by simp
  have h₃ : |-r| ≤ 1 := by rwa [abs_neg]
  have h₄ : Word.Bounded nil := trivial
  unfold tour
  rcases row_formula r nil m with ⟨a,b,c,d,-,-⟩
  rcases column_formula 1 (row r nil m) m with ⟨e,f,g,h⟩
  rcases row_formula (-r) (column 1 (row r nil m) m) m with ⟨i,j,k,l,-,-⟩
  rcases column_formula (-1) (row (-r) (column 1 (row r nil m) m) m) m with ⟨p,q,s,t⟩
  refine ⟨⟨?_,?_,column_bounded h₂ (row_bounded h₃ (column_bounded h₁
    (row_bounded hr h₄ m) m) m) m,h₄⟩,?_,?_⟩
  · rw [p,i,e,a]; ring
  · rw [q,j,f,b]; ring
  · rw [t,l,h,d,length]; omega
  rw [s,k,g,c,f,b,y,area]
  ring
#print axioms tour_cost

end ADM.Slice.GraphFlux.ProperNormal.Horizon
