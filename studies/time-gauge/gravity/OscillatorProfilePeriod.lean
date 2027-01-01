import OscillatorProfilePacket

/-! # The remaining ambiguity is a single discrete global rescaling -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


variable {m c : ℝ} {σ₀ σ τ : R}

theorem phase_scale_iff (hm : m ≠ 0) (hc : c ≠ 0) (h : Positive σ) (k : Positive τ) :
    cosProfile (m • -elapsed c σ τ) = 1 ↔
      ∃ n : ℤ, τ = Real.exp ((n:ℝ) * (2*Real.pi) * c / m) • σ := by
  have e : cosProfile (m • -elapsed c σ τ) = cosProfile (m • elapsed c σ τ) := by
    apply eval_ext
    intro x
    rw [smul_neg,cos_eval,map_neg,Real.cos_neg,cos_eval]
  rw [e,phase_iff]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,eval_ext (fun x => ?_)⟩
    have b := hn x
    rw [map_smul,smul_eq_mul,elapsed_eval c h k,←mul_div_assoc] at b
    have g : Real.log (eval x τ / eval x σ) = (n:ℝ) * (2*Real.pi) * c / m :=
      (eq_div_iff hm).mpr (by rw [mul_comm]; exact (div_eq_iff hc).mp b)
    rw [map_smul,smul_eq_mul,←g,Real.exp_log (div_pos (k x) (h x)),div_mul_cancel₀ _ (h x).ne']
  · rintro ⟨n,hn⟩
    refine ⟨n,fun x => ?_⟩
    rw [map_smul,smul_eq_mul,elapsed_eval c h k,hn,map_smul,smul_eq_mul,
      mul_div_cancel_right₀ _ (h x).ne',Real.log_exp]
    field_simp

/-- Every positive profile is distinguished up to one common winding.
A spatially varying choice of the integer is impossible. -/
theorem packet_period (hm : m ≠ 0) (hc : c ≠ 0) (h₀ : Positive σ₀)
    (h : Positive σ) (k : Positive τ) :
    (∃ z : ℂ, packet m c σ₀ τ = z • packet m c σ₀ σ) ↔
      ∃ n : ℤ, τ = Real.exp ((n:ℝ) * (2*Real.pi) * c / m) • σ :=
  (same_ray_iff m c h₀ σ τ).trans (phase_scale_iff hm hc h k)

theorem period (hm : m ≠ 0) (hc : c ≠ 0) (h : Positive σ) (k : Positive τ) :
    (∀ ψ, state m c σ τ ψ = ψ) ↔
      ∃ n : ℤ, τ = Real.exp ((n:ℝ) * (2*Real.pi) * c / m) • σ :=
  (detects_kernel m c Fixed.one_positive σ τ).symm.trans
    (packet_period hm hc Fixed.one_positive h k)

/-- One spatial point calibrated in common removes the phase ambiguity. -/
theorem packet_anchored (hm : m ≠ 0) (hc : c ≠ 0) (h₀ : Positive σ₀)
    (h : Positive σ) (k : Positive τ) {x : Point} (hx : eval x σ = eval x τ) :
    (∃ z : ℂ, packet m c σ₀ τ = z • packet m c σ₀ σ) ↔ τ = σ := by
  refine ⟨fun hz => ?_,fun e => ⟨1,by rw [one_smul,e]⟩⟩
  obtain ⟨n,hn⟩ := (packet_period hm hc h₀ h k).mp hz
  rw [hn,map_smul,smul_eq_mul] at hx
  have b := mul_right_cancel₀ (h x).ne' (hx.symm.trans (one_mul _).symm)
  rw [hn,b,one_smul]

/-- The same conclusion for a common normalization of the two profiles. -/
theorem packet_normalized (hm : m ≠ 0) (hc : c ≠ 0) (h₀ : Positive σ₀)
    (h : Positive σ) (k : Positive τ) (he : avg σ = avg τ) :
    (∃ z : ℂ, packet m c σ₀ τ = z • packet m c σ₀ σ) ↔ τ = σ := by
  refine ⟨fun hz => ?_,fun e => ⟨1,by rw [one_smul,e]⟩⟩
  obtain ⟨n,hn⟩ := (packet_period hm hc h₀ h k).mp hz
  rw [hn,map_smul,smul_eq_mul] at he
  have b := mul_right_cancel₀ (avg_pos _ h).ne' (he.symm.trans (one_mul _).symm)
  rw [hn,b,one_smul]

#print axioms packet_period
#print axioms period
#print axioms packet_anchored
#print axioms packet_normalized
end ADM.Quantum.HalfFock.Oscillator.Profile
