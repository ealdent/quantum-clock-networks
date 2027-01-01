import SliceHarmonicWindow
import SliceHarmonicClockExact

/-! # The exact resolution threshold and a quantitative lower bound from the full range of lags -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Confidence.Harmonic
open Pair GroupLaw Resolve
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {v : E} {B c d e T : ℝ}

theorem every_band (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ k : ℝ, Estimate a b k := ⟨_,estimate ha hab⟩

/-- A fixed state, with no energy-domain restriction, has a nonzero error
floor even if each binary experiment may depend on the candidate times. -/
theorem fixed_state (hu : GroupLaw U) (hl : Lower U c) (hv : ‖v‖ = 1)
    (hd : 0 ≤ d) (hT : 4*d < T) :
    ∃ m : ℝ, 0 < m ∧ ∀ ε : ℝ, Event.Pairs U v T d ε → m ≤ ε :=
  state_gap every_band hu hl hv hd hT

theorem perfect_iff (hu : GroupLaw U) (hl : Lower U c) (hv : ‖v‖ = 1)
    (hd : 0 ≤ d) :
    (∃ M : Event.Measurement ℝ E, Event.Reads U M v T d 0) ↔ T ≤ 4*d :=
  exact_iff every_band hu hl hv hd

theorem tradeoff (hu : GroupLaw U) (hl : Lower U c) (hv : ‖v‖ = 1)
    (hb : MeanBound U c v B) (hd : 0 < d) (hT : 4*d < T)
    (h : Event.Pairs U v T d e) :
    Real.exp (-(2*(Real.pi*d*T/(T-4*d))*B)) + (max 0 (1-2*e))^2 ≤ 1 := by
  rw [← cost_clock hd hT]
  exact Estimate.pairs (estimate (a := 2*d) (b := T/2) (by positivity) (by linarith))
    (cost_pos (by positivity) (by linarith)) hu hl hv hb h

theorem logarithmic (hu : GroupLaw U) (hl : Lower U c) (hv : ‖v‖ = 1)
    (hb : MeanBound U c v B) (hd : 0 < d) (hT : 4*d < T)
    (he : e ≤ 1/2) (h : Event.Pairs U v T d e) :
    Real.log (1/(4*e*(1-e))) / (2*(Real.pi*d*T/(T-4*d))) ≤ B := by
  have hh := tradeoff hu hl hv hb hd hT h
  rw [max_eq_right (by linarith : 0 ≤ 1-2*e)] at hh
  have hp : 0 < 2*(Real.pi*d*T/(T-4*d)) := by
    rw [← cost_clock hd hT]
    exact mul_pos (by norm_num) (cost_pos (by positivity) (by linarith))
  have hl' : Real.exp (-(2*(Real.pi*d*T/(T-4*d))*B)) ≤ 4*e*(1-e) := by
    linarith only [hh]
  have hg := Real.log_le_log (Real.exp_pos _) hl'
  rw [Real.log_exp] at hg
  rw [div_le_iff₀ hp,one_div,Real.log_inv]
  linarith only [hg]

#print axioms every_band
#print axioms fixed_state
#print axioms perfect_iff
#print axioms tradeoff
#print axioms logarithmic

end Confidence.Harmonic

end ADM.Slice
