import SliceHorizonRows
import SliceHorizonTune

/-! # The even-length optimum uses two opposite pulse orders -/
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

def forward (m : ℕ) (r : ℝ) := row r (column 1 nil m) m

def backward (m : ℕ) (r : ℝ) := column 1 (row r nil m) m

theorem rectangle {r : ℝ} (m : ℕ) (hr : |r| ≤ 1) :
    Closed (forward m r) (backward m r) ∧ (forward m r).length = 2*m ∧
    (backward m r).length = 2*m ∧ (forward m r).area - (backward m r).area = (m:ℝ)^2 * r := by
  have h₁ : |(1:ℝ)| ≤ 1 := by simp
  have h₂ : Bounded nil := trivial
  unfold forward backward
  rcases row_formula r (column 1 nil m) m with ⟨a,b,c,d,-,-⟩
  rcases column_formula 1 (row r nil m) m with ⟨e,f,g,h⟩
  rcases row_formula r nil m with ⟨i,j,k,l,-,-⟩
  rcases column_formula 1 nil m with ⟨p,q,s,t⟩
  refine ⟨⟨?_,?_,row_bounded hr (column_bounded h₁ h₂ m) m,
    column_bounded h₁ (row_bounded hr h₂ m) m⟩,?_,?_,?_⟩
  · rw [a,e,i,p]
  · rw [b,q,f,j]
  · rw [d,t,length,zero_add,two_mul]
  · rw [h,l,length,zero_add,two_mul]
  rw [c,q,s,g,k,y]
  ring

theorem attain (m : ℕ) (θ φ : ℝ) :
    ∃ w v : Word, ∃ a : ℝ, Closed w v ∧ w.length = 2*m ∧ v.length = 2*m ∧
      plus w v a θ = (1 + visibility (m^2 * |θ-φ|))/2 ∧
      plus w v a φ = (1 - visibility (m^2 * |θ-φ|))/2 := by
  obtain ⟨r,hr,ht⟩ := tune (sq_nonneg (m:ℝ)) θ φ
  obtain ⟨h,ha,hb,hd⟩ := rectangle m hr
  rw [← hd] at ht
  exact ⟨_,_,_,h,ha,hb,centered_law ht⟩
#print axioms rectangle
#print axioms attain

end ADM.Slice.GraphFlux.ProperNormal.Horizon
