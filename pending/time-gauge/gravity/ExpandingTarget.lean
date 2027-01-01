import ExpandingLevel

/-! # A detector transported from a geometry selected by a clock value -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open HalfFock (embed P Space field)
open HalfFock.Oscillator.Profile (Positive excited excited_ne excited_orthogonal excited_initial state state_core state_chain)
open HalfFock.Oscillator.Profile.Readout (projector probability probability_formula)
open scoped InnerProductSpace ComplexConjugate
namespace Moving

variable {m c : ℝ} {U : Q → R} {z : Q}

open HalfFock.Oscillator (cosProfile sinProfile cos_eval sin_eval)
open HalfFock.Oscillator.Profile (elapsed elapsed_eval spin_field onCore state_norm)
open HalfFock (field_smul)

def target (c s : ℝ) (u : R) : R := Real.exp (rateH c * s) • u
def phaseAt (m s : ℝ) : ℂ := Complex.exp ((m * s : ℝ) * Complex.I)
def hand (m c : ℝ) (U : Q → R) (s : ℝ) := pair m c U 1 (phaseAt m s)

theorem phase_norm (m s : ℝ) : ‖phaseAt m s‖ = 1 := by rw [phaseAt,Complex.norm_exp]; simp

theorem target_positive (c s : ℝ) {u : R} (h : Positive u) : Positive (target c s u) := by
  intro x
  rw [target,map_smul,smul_eq_mul]
  exact mul_pos (Real.exp_pos _) (h x)

theorem target_time (s : ℝ) {u : R} (hc : c ≠ 0) (h : Positive u) (x : Point) :
    eval x (HalfFock.Oscillator.Profile.elapsed (rateH c) u (target c s u)) = s := by
  rw [elapsed_eval _ h (target_positive c s h),target,map_smul,smul_eq_mul,
    mul_div_cancel_right₀ _ (h x).ne',Real.log_exp,mul_div_cancel_left₀ _ (rate_nonzero hc)]

theorem backward (m s : ℝ) {u : R} (hc : c ≠ 0) (h : Positive u) :
    state m (rateH c) (target c s u) u (embed (HalfFock.field u)) = phaseAt m s • embed (HalfFock.field u) := by
  let L := m • -HalfFock.Oscillator.Profile.elapsed (rateH c) (target c s u) u
  have b (x : Point) : eval x L = m * s := by
    unfold L
    rw [map_smul,smul_eq_mul]
    conv_rhs => rw [←target_time s hc h x]
    simp only [HalfFock.Oscillator.Profile.elapsed,map_neg,map_smul,map_sub,smul_eq_mul]
    ring
  have d : cosProfile L * u = Real.cos (m*s) • u := by
    apply eval_ext
    intro x
    rw [map_mul,cos_eval,b,map_smul,smul_eq_mul]
  have e : sinProfile L * u = Real.sin (m*s) • u := by
    apply eval_ext
    intro x
    rw [map_mul,sin_eval,b,map_smul,smul_eq_mul]
  rw [state_core,onCore,spin_field,d,e,field_smul,field_smul,map_add,map_smul,map_smul,
    map_smul,phaseAt,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,
    add_smul,smul_smul,mul_comm Complex.I]

def detector (u : R) : Space :=
  embed 1 + (‖embed (HalfFock.field u)‖:ℂ)⁻¹ • embed (HalfFock.field u)

theorem at_target (m s : ℝ) (hc : c ≠ 0) (h : Positive (U z)) :
    embed (hand m c U s z) = state m (rateH c) (target c s (U z)) (sigma z) (detector (U z)) := by
  have e := congrArg (state m (rateH c) (U z) (sigma z)) (backward m s hc h)
  rw [state_chain,map_smul] at e
  have t : state m (rateH c) (target c s (U z)) (sigma z) (embed 1) = embed 1 := by
    rw [state_core,HalfFock.Oscillator.Profile.Fixed.core_one]
  rw [hand,pair,one_smul,map_add,map_smul,first,unit,map_smul,level_eq,excited,state_norm,
    detector,map_add,t,map_smul,e,smul_comm]

#print axioms target_time
#print axioms backward
#print axioms at_target
end Moving

end ADM.Quantum.Response
