import ExpandingVisit

/-! # Two settings are sufficient and a full period is invisible -/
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

def quarter (m : ℝ) := (Real.pi / 2) / m

def TwoSettings (m c : ℝ) (U : Q → R) (z : Q) (s t : ℝ) :=
  chance m c U 0 s z = chance m c U 0 t z ∧
  chance m c U (quarter m) s z = chance m c U (quarter m) t z

theorem same_test (c : ℝ) (hm : m ≠ 0) (h : Positive (U z)) (s t : ℝ) :
    TwoSettings m c U z s t ↔ ∃ n : ℤ, (n:ℝ)*(2*Real.pi) = m*(s-t) := by
  have q (x : ℝ) : m*(x-quarter m) = m*x-Real.pi/2 := by
    rw [quarter,mul_sub,mul_div_cancel₀ _ hm]
  simp only [TwoSettings,law m c h,sub_zero,q,Real.cos_sub_pi_div_two]
  constructor
  · rintro ⟨h₁,h₂⟩
    apply (Real.cos_eq_one_iff _).mp
    rw [mul_sub,Real.cos_sub,show Real.cos (m*s) = Real.cos (m*t) by linarith,
      show Real.sin (m*s) = Real.sin (m*t) by linarith]
    nlinarith [Real.sin_sq_add_cos_sq (m*t)]
  · intro e
    have k := (Real.cos_eq_one_iff _).mpr e
    have l := Real.sin_eq_zero_iff_cos_eq.mpr (Or.inl k)
    have b : m*s = m*t + m*(s-t) := by ring
    rw [b,Real.cos_add,Real.sin_add,k,l]
    simp

theorem complete_alias (c : ℝ) (hm : m ≠ 0) (h : Positive (U z)) (s t : ℝ) :
    TwoSettings m c U z s t ↔ hand m c U s = hand m c U t := by
  constructor
  · intro k
    have e := (Real.cos_eq_one_iff _).mpr ((same_test c hm h s t).mp k)
    have d := Real.sin_eq_zero_iff_cos_eq.mpr (Or.inl e)
    have b : phaseAt m s = phaseAt m t := by
      have v : m*s = m*t + m*(s-t) := by ring
      rw [phaseAt,phaseAt,v,Complex.ofReal_add,add_mul,Complex.exp_add,
        Complex.exp_mul_I ((m*(s-t):ℝ):ℂ),←Complex.ofReal_cos,←Complex.ofReal_sin,e,d]
      simp
    rw [hand,hand,b]
  · intro e
    simp only [TwoSettings,chance,e,and_self]

#print axioms same_test
#print axioms complete_alias
end Moving

end ADM.Quantum.Response
