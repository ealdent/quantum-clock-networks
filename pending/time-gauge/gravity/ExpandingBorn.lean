import ExpandingTarget

/-! # A relational probability with both constraints preserved -/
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

theorem hand_norm (m c : ℝ) (h : Positive (U z)) (s : ℝ) : ‖embed (hand m c U s z)‖ ^ 2 = 2 := by
  rw [hand,pair_norm m c h,norm_one,phase_norm]
  norm_num

theorem hand_ne (m c : ℝ) (h : Positive (U z)) (s : ℝ) : embed (hand m c U s z) ≠ 0 := by
  have d := hand_norm m c h s
  intro e
  rw [e,norm_zero] at d
  norm_num at d

theorem Reference.hand (h : Reference c U z) (hc : c ≠ 0) (m s : ℝ) :
    Solves m c z (Moving.hand m c U s) := h.pair hc m _ _

theorem Reference.test (h : Reference c U z) (hc : c ≠ 0) (m s : ℝ)
    {F : Family} (k : Solves m c z F) : Solves m c z (select (Moving.hand m c U s) F) :=
  (h.hand hc m s).select k (hand_ne m c h.positive s)

def chance (m c : ℝ) (U : Q → R) (s t : ℝ) (z : Q) : ℝ :=
  probability (embed (hand m c U s z)) (embed (hand m c U t z))

theorem Reference.conserved (h : Reference c U z) (hc : c ≠ 0) (m s t : ℝ)
    {v A} (k : Direction m c z v A) :
    HasDerivAt (fun u => chance m c U s t (line z v u)) 0 0 :=
  (h.hand hc m s).born (h.hand hc m t) (hand_ne m c h.positive s) (hand_ne m c h.positive t) k

theorem phase_sub (m s t : ℝ) : conj (phaseAt m s) * phaseAt m t = phaseAt m (t-s) := by
  rw [phaseAt,phaseAt,phaseAt,←Complex.exp_conj,←Complex.exp_add,map_mul,Complex.conj_ofReal,
    Complex.conj_I]
  congr 1
  push_cast
  ring

theorem hand_inner (m c : ℝ) (h : Positive (U z)) (s t : ℝ) :
    ⟪embed (hand m c U s z),embed (hand m c U t z)⟫_ℂ = 1 + phaseAt m (t-s) := by
  rw [hand,hand,pair_inner m c h,map_one,one_mul,phase_sub]

theorem law (m c : ℝ) (h : Positive (U z)) (s t : ℝ) :
    chance m c U s t z = (1 + Real.cos (m*(t-s))) / 2 := by
  rw [chance,probability_formula (hand_ne m c h s),hand_norm m c h,hand_norm m c h,
    hand_inner m c h,norm_add_sq (𝕜 := ℂ),norm_one,phase_norm,RCLike.inner_apply]
  rw [phaseAt,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp [-Complex.ofReal_cos,-Complex.ofReal_sin]
  ring

theorem tick (c : ℝ) (hm : m ≠ 0) (h : Positive (U z)) :
    chance m c U 0 0 z = 1 ∧ chance m c U (Real.pi / m) 0 z = 0 := by
  rw [law m c h,law m c h,sub_zero,mul_zero,Real.cos_zero,zero_sub,mul_neg,
    mul_div_cancel₀ _ hm,Real.cos_neg,Real.cos_pi]
  norm_num

#print axioms Reference.test
#print axioms Reference.conserved
#print axioms hand_inner
#print axioms law
#print axioms tick
end Moving

end ADM.Quantum.Response
