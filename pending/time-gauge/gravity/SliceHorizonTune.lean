import SliceHorizonVisibility

/-! # Optimal strength and reference phase for two hypotheses -/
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
variable {w v : Word} {B : ℝ}

/-- Both quadratures, including negative attenuation, are allowed.
    A zero gap needs no special non-vanishing assumption. -/
theorem tune (hB : 0 ≤ B) (θ φ : ℝ) :
    ∃ r : ℝ, |r| ≤ 1 ∧ B*r*(θ-φ) = min (B*|θ-φ|) π := by
  let D := B*(θ-φ)
  have he : |D| = B*|θ-φ| := by rw [abs_mul,abs_of_nonneg hB]
  rw [← he]
  by_cases hd : D = 0
  · exact ⟨0,by simp,by simp [hd,Real.pi_pos.le]⟩
  refine ⟨(min |D| π)/D,?_,?_⟩
  · rw [abs_div,abs_of_nonneg (le_min (abs_nonneg _) Real.pi_pos.le),
      div_le_iff₀ (abs_pos.mpr hd),one_mul]
    exact min_le_left _ _
  rw [mul_comm B, mul_assoc, show B*(θ-φ) = D from rfl,div_mul_cancel₀ _ hd]

def centeredPhase (w v : Word) (θ φ : ℝ) :=
  (w.area-v.area)*((θ+φ)/2) + π/2

theorem centered_law {θ φ : ℝ}
    (h : (w.area-v.area)*(θ-φ) = min (B*|θ-φ|) π) :
    plus w v (centeredPhase w v θ φ) θ = (1 + visibility (B*|θ-φ|))/2 ∧
    plus w v (centeredPhase w v θ φ) φ = (1 - visibility (B*|θ-φ|))/2 := by
  unfold plus centeredPhase visibility
  rw [show (w.area-v.area)*θ - ((w.area-v.area)*((θ+φ)/2)+π/2) =
      (w.area-v.area)*(θ-φ)/2-π/2 by ring,
    show (w.area-v.area)*φ - ((w.area-v.area)*((θ+φ)/2)+π/2) =
      -((w.area-v.area)*(θ-φ)/2)-π/2 by ring,
    Real.cos_sub_pi_div_two,Real.cos_sub_pi_div_two,Real.sin_neg,h,sub_eq_add_neg (1:ℝ)]
  exact ⟨rfl,rfl⟩
#print axioms tune
#print axioms centered_law

end ADM.Slice.GraphFlux.ProperNormal.Horizon
