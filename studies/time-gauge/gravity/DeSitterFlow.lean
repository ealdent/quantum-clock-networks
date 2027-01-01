import DeSitterFlowRisk

/-! # The tensor oscillator on the full three-torus mode lattice

A calibrated nonzero branch has a strongly continuous tensor evolution
and a nonrecurrent Gaussian state. Three bounded Weyl probes recover its
volume time in expectation. A single copy cannot perfectly distinguish
the different readings. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter
open ADM.Gowdy.UV (Step)
open Real Filter
open scoped Topology
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 220000

open scoped InnerProductSpace

theorem calibrated (e : Enumeration) {c : ℝ} (hc : c ≠ 0) (s t : ℝ) (i : ℕ) :
    Implements e (fun k => corrected c k s t) (evolution e c s t) ∧
    evolution e c s t (vacuum e c s) = vacuum e c t ∧
    probeTime c (waveNumber e i) (vacuum e c t) i = reading c (slice c t) ∧
    0 < ‖⟪vacuum e c s,vacuum e c t⟫_ℂ‖ ∧
    (s ≠ t → ¬ ∃ z : ℂ, ‖z‖ = 1 ∧ vacuum e c s = z • vacuum e c t) :=
  ⟨covariance e c s t,carries_vacuum e c s t,
    (time_from_probe e c t i hc).trans (reads c t hc).symm,
    overlap_positive e c s c t,no_return e c t hc s⟩

#print axioms calibrated

end ADM.Quantum.HJ.Flow.DeSitter
