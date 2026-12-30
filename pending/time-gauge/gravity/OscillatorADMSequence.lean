import OscillatorADMJet

/-! # A single admissible sequence in the compact-open normal graph -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

namespace Smoothing
open Set
open Classical


variable {m c : ℝ} {σ₀ σ r : R} {p : P} {F : R → P} {ε : ℝ}

theorem GraphNorm.toError (hc : c ≠ 0) (hs : Profile.Positive σ)
    (h : GraphNorm m c σ₀ p F σ r (ε / (‖-Complex.I*(c:ℂ)‖ + 1))) (he : 0 < ε) :
    Error m c σ₀ p F σ r ε := by
  let z := -Complex.I*(c:ℂ)
  let δ := ε/(‖z‖+1)
  have de : δ ≤ ε := div_le_self he.le (le_add_of_nonneg_left (norm_nonneg _))
  have d : _root_.deriv (fun t : ℝ => state m c σ₀ (σ+t • r) (embed p)) 0 =
      slope m c σ₀ p σ r := (state_derivative m c σ₀ hs r p).deriv
  constructor
  · rw [state_core]
    exact h.value.trans_le de
  · rw [d]
    exact h.first.trans_le de
  · exact h.action.trans_le de
  have e := state_equation m hc σ₀ hs r p
  rw [d] at e
  rw [←sub_zero (residual _ _ _ _ _),←e,residual,add_sub_add_comm,←smul_sub]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul]
  apply (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.first.le (norm_nonneg _))
    h.action).trans_eq
  change ‖z‖*δ + δ = ε
  rw [←add_one_mul,show δ = ε/(‖z‖+1) from rfl,mul_div_cancel₀ _ (by positivity)]

/-- One ordinary sequence works for all compact sets of positive profiles
and all compact sets of smooth lapse directions in the sup norm, even if
both have infinite linear span. Neither family is an input to the sequence. -/
theorem compact_graph (m : ℝ) (hc : c ≠ 0) (σ₀ : R) (p : P)
    {S T : Set R} (h : CompactSet S) (k : CompactSet T)
    (hp : ∀ σ ∈ S, Profile.Positive σ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ σ ∈ S, ∀ r ∈ T, Error m c σ₀ p (trial m c σ₀ p n) σ r ε := by
  filter_upwards [compact_jet m c σ₀ p h k hp (ε/(‖-Complex.I*(c:ℂ)‖+1))
    (by positivity)] with n hn σ a r b
  exact (hn σ a r b).toError hc (hp σ a) he

#print axioms GraphNorm.toError
#print axioms compact_graph
end Smoothing
end ADM.Quantum.HalfFock.Oscillator.Approx
