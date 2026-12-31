import SliceHorizonLag
import SliceHorizonPolicyCost

/-! # Sharp loss of proper-time contrast even with variable settings -/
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
abbrev Menu (c : ℝ) := {s : Setting // Fits c s}

def law (c t : ℝ) (s : Menu c) := s.val.prob c (conformal c (flat t))

theorem law_range (hc : 0 < hubble c) (t : ℝ) (s : Menu c) :
    law c t s ∈ Icc (1/16:ℝ) (15/16) := by
  rw [law,flat_conformal]
  exact (s.property.works hc (eta_neg hc t)).range

theorem law_close (hc : 0 < hubble c) (t : ℝ) (hu : 0 < u) (s : Menu c) :
    |law c t s - law c (t+u) s| ≤ lag c u / size c t / 2 := by
  simp only [law,flat_conformal]
  rw [abs_sub_comm]
  have h := s.property.prob_close hc (DeSitter.eta c (t+u)) (DeSitter.eta c t)
  rwa [eta_lag hc,abs_of_pos (div_pos (lag_pos hc hu) (size_pos c t))] at h

theorem law_separates (hc : 0 < hubble c) :
    ∃ s : Menu c, ∀ᶠ t in atTop, ∀ u > 0,
      sensitivity * (lag c u / size c t) ≤ law c (t+u) s - law c t s := by
  obtain ⟨s,hs,he⟩ := fixed_setting hc
  refine ⟨⟨s,hs⟩,?_⟩
  filter_upwards [small_late hc] with t ht
  intro u hu
  have hle : DeSitter.eta c t ≤ DeSitter.eta c (t+u) := by
    rw [← sub_nonneg,eta_lag hc]
    exact (div_pos (lag_pos hc hu) (size_pos _ _)).le
  have hk : |DeSitter.eta c (t+u)| ≤ 1/4 := by
    rw [abs_of_neg (eta_neg hc _)]
    rw [abs_of_neg (eta_neg hc _)] at ht
    linarith
  simp only [law,flat_conformal]
  rw [← eta_lag hc]
  exact he ht hk hle
#print axioms law_range
#print axioms law_close
#print axioms law_separates

end ADM.Slice.GraphFlux.ProperNormal.Horizon
