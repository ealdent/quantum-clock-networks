import SliceWeylParity
import SliceStoneWeak

/-! # A strictly positive phase error on any fixed time window. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock.Escape
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open MeasureTheory
open scoped InnerProduct Real
variable {a E T b : ℝ} {μ ν : Occ} {v w : Space}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200

/-- Unaveraged squared phase error and its integral. -/
def separation (a t : ℝ) := 2 * (1 - Real.cos (a*t))

def trial (T a : ℝ) := ∫ t in (0:ℝ)..T, separation a t

theorem phase_dist (E a t : ℝ) :
    ‖phase (-(E*t)) - phase (-(a*t))‖ ^ 2 = separation (E-a) t := by
  rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,
    phase_norm,phase_norm,← phase_neg,← phase_add,
    show -(E*t) + - -(a*t) = -((E-a)*t) by ring]
  unfold separation phase
  rw [Complex.exp_ofReal_mul_I_re,Real.cos_neg]
  ring

theorem trial_eq (T : ℝ) (ha : a ≠ 0) :
    trial T a = 2 * (T - Real.sin (a*T) / a) := by
  let f (t : ℝ) := 2 * (t - Real.sin (a*t) / a)
  have hd (t : ℝ) : HasDerivAt f (separation a t) t := by
    convert ((hasDerivAt_id' t).sub
      (((hasDerivAt_id' t).const_mul a).sin.div_const a)).const_mul 2 using 1
    rw [separation,mul_one,mul_div_cancel_right₀ _ ha]
  rw [trial,intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=f)
      (fun t _ => hd t) ((show Continuous (separation a) by unfold separation; fun_prop).intervalIntegrable _ _)]
  simp [f]

theorem trial_pos (ht : 0 < T) (ha : a ≠ 0) : 0 < trial T a := by
  have h := Real.abs_sin_lt_abs (mul_ne_zero ha ht.ne')
  rw [abs_mul,abs_of_pos ht] at h
  rw [trial_eq T ha]
  refine mul_pos zero_lt_two (sub_pos.mpr ((le_abs_self _).trans_lt ?_))
  rw [abs_div,div_lt_iff₀ (abs_pos.mpr ha),mul_comm T]
  exact h

theorem trial_high (ht : 0 < T) (ha : 2/T < a) : T ≤ trial T a := by
  have hp := lt_trans (div_pos zero_lt_two ht) ha
  have hl : Real.sin (a*T) / a ≤ T/2 := by
    rw [div_le_iff₀ hp]
    linarith only [(div_lt_iff₀ ht).mp ha,Real.sin_le_one (a*T)]
  rw [trial_eq T hp.ne']
  linarith
#print axioms phase_dist
#print axioms trial_eq
#print axioms trial_pos
#print axioms trial_high

end Tidal.Fock.Escape

end ADM.Slice
