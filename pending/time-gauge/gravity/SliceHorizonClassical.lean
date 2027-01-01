import SliceHorizonBudget

/-! # A matching late-time test with a single calibrated detector -/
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
open Osgood.Quadratic.Canonical.Trials

/-- The same detector works for all late times and all positive lags.
    Calibration consumes a quarter of the guaranteed probability gap. -/
theorem repetition_upper (hc : 0 < hubble c) :
    ∃ s : Menu c, ∀ᶠ t in atTop, ∀ u > 0, ∀ a b δ e : ℝ, ∀ n : ℕ,
    a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 →
    |a-law c t s| ≤ δ → |b-law c (t+u) s| ≤ δ →
    δ ≤ sensitivity * (lag c u / size c t) / 4 →
    0 < n → 0 < e → 8 * size c t ^ 2 * Real.log (4/e) ≤ n * sensitivity^2 * lag c u ^ 2 →
    risk (coin a) (@defeat (law c t s) (law c (t+u) s) n) ≤ e ∧
      risk (coin b) (@defeat (law c (t+u) s) (law c t s) n) ≤ e := by
  obtain ⟨s,hs⟩ := law_separates hc
  refine ⟨s,?_⟩
  filter_upwards [hs] with t ht
  intro u hu a b δ e n ha hb hp hq hd hn he hsize
  have hw := enough hc hu hd (ht u hu) hsize
  exact Setting.pair_budget (s:=s.val) ha hb hp hq hw.1 hn he hw.2
#print axioms repetition_upper

end ADM.Slice.GraphFlux.ProperNormal.Horizon
