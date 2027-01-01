import SliceFluxProper

/-! # Spacelike condition and single electric or magnetic component weights -/
noncomputable section
namespace ADM.Slice.GraphFlux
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
variable {p q : Lattice} {T : R} {w r : ℝ}
open HJ.Flow
open Tidal (Slot)

theorem proper_spacelike (c : ℝ) (τ : R) :
    Spacelike (conformal c τ) ↔
      ∀ x, ∑ i, eval x (chart.d i τ) ^ 2 < size c (eval x τ) ^ 2 := by
  unfold Spacelike
  apply forall_congr'
  intro x
  simp only [mag,normal,map_sum,map_pow,slope_eta,div_pow,← Finset.sum_div]
  rw [div_lt_iff₀ (sq_pos_of_pos (size_pos c _)),one_mul]

def slot (A : Data) : Slot → R
  | .E i j => A.1 i j
  | .B i j => A.2 i j

def unitEntry (g : R) (i j : I) : Tensor R :=
  fun a b => if i=a ∧ j=b then g else 0

def single (g : R) : Slot → Data
  | .E i j => (unitEntry g i j,0)
  | .B i j => (0,unitEntry g i j)

theorem dot_single (g : R) (u : Slot) (F : Data) :
    dot (single g u) F = g * slot F u := by
  have he (A : Tensor R) (i j : I) : pair (unitEntry g i j) A = g * A i j := by
    unfold pair
    rw [Finset.sum_eq_single i,Finset.sum_eq_single j]
    · simp [unitEntry]
    · intro b _ hb
      simp [unitEntry,Ne.symm hb]
    · simp
    · intro a _ ha
      simp [unitEntry,Ne.symm ha]
    · simp
  cases u <;> simp [single,slot,dot,he,pair_comm (0:Tensor R),pair_zero]

#print axioms proper_spacelike
#print axioms dot_single

end ADM.Slice.GraphFlux
