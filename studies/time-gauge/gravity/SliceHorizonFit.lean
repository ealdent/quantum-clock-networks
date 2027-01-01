import SliceHorizonRest

/-! # Exact admissibility and contraction for each local pulse setting -/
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
variable {c d t u z y ε e : ℝ}
def Fits (c : ℝ) (s : Setting) :=
  0 < shrink c (amount s.first) ∧ 0 < shrink c (amount s.second)

def reduction (c : ℝ) (s : Setting) :=
  shrink c (amount s.second) * shrink c (amount s.first)

variable {s : Setting}

theorem shrink_pos (hc : 0 < hubble c) (hz : z < 0) {n : ℕ}
    (h : Safe c (flat z) (amount n)) : 0 < shrink c (amount n) := by
  have hh := h.finish (amount_pos n).le
  rw [flat_stepHeight hc,flat_chart hc] at hh
  exact lt_of_not_ge fun hn => (mul_nonneg_of_nonpos_of_nonpos hn hz.le).not_gt hh

theorem fits_iff (hc : 0 < hubble c) (hz : z < 0) (s : Setting) :
    Fits c s ↔ admissible c (flat z) s.first s.second := by
  unfold admissible
  rw [flat_stepHeight hc]
  exact ⟨fun h => ⟨flat_safe hc hz h.1,flat_safe hc (mul_neg_of_pos_of_neg h.1 hz) h.2⟩,
    fun h => ⟨shrink_pos hc hz h.1,
      shrink_pos hc (mul_neg_of_pos_of_neg (shrink_pos hc hz h.1) hz) h.2⟩⟩

theorem Fits.reduction_range (h : Fits c s) (hc : 0 < hubble c) :
    0 < reduction c s ∧ reduction c s ≤ 1 := by
  have hl (n : ℕ) : shrink c (amount n) ≤ 1 :=
    sub_le_self _ (mul_pos hc (amount_pos n)).le
  exact ⟨mul_pos h.2 h.1,mul_le_one₀ (hl _) h.1.le (hl _)⟩

theorem flat_target (hc : 0 < hubble c) (s : Setting) (z : ℝ) :
    s.target c (flat z) =
      (flat (reduction c s * z),carrier (band s.bandBit) (mask s.atMark s.width)) := by
  rw [Setting.target,settled,Setting.detector,start,flat_step hc,flat_step hc,reduction,mul_assoc]
#print axioms shrink_pos
#print axioms fits_iff
#print axioms Fits.reduction_range
#print axioms flat_target

end ADM.Slice.GraphFlux.ProperNormal.Horizon
