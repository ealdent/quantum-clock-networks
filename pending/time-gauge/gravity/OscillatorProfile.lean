import OscillatorProfileObservables

/-! # Conditional profile dynamics, the spatial test and bounded readout -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

namespace Readout

/-- Four binary probabilities for each smooth real test, at fixed reference. -/
def Same (m c : ℝ) (σ₀ σ τ : R) := ∀ f : R,
  readings m c σ₀ τ f 1 = readings m c σ₀ σ f 1 ∧
  readings m c σ₀ τ f (-1) = readings m c σ₀ σ f (-1) ∧
  readings m c σ₀ τ f Complex.I = readings m c σ₀ σ f Complex.I ∧
  readings m c σ₀ τ f (-Complex.I) = readings m c σ₀ σ f (-Complex.I)

variable {m c : ℝ} {σ₀ σ τ : R}

theorem same_iff_packet :
    Same m c σ₀ σ τ ↔ packet m c σ₀ τ = packet m c σ₀ σ := by
  constructor
  · intro h
    apply packet_ext
    intro f
    obtain ⟨a,b,d,e⟩ := h f
    rw [←amplitude_eq,←amplitude_eq]
    simp only [amplitude,calibrated,a,b,d,e]
  · intro h f
    simp only [readings,h,and_self]

theorem same_iff_ray : Same m c σ₀ σ τ ↔
    ∃ z : ℂ, packet m c σ₀ τ = z • packet m c σ₀ σ := by
  rw [same_iff_packet]
  refine ⟨fun h => ⟨1,by rw [one_smul,h]⟩,?_⟩
  rintro ⟨z,h⟩
  have b := packet_overlap m c σ₀ τ
  rw [h,inner_smul_right,packet_overlap,mul_one] at b
  rwa [b,one_smul] at h

theorem complete (h₀ : Positive σ₀) : Same m c σ₀ σ τ ↔ ∀ ψ, state m c σ τ ψ = ψ :=
  same_iff_ray.trans (detects_kernel m c h₀ σ τ)

theorem ambiguity (hm : m ≠ 0) (hc : c ≠ 0) (h₀ : Positive σ₀)
    (h : Positive σ) (k : Positive τ) : Same m c σ₀ σ τ ↔
      ∃ n : ℤ, τ = Real.exp ((n:ℝ) * (2*Real.pi) * c / m) • σ :=
  same_iff_ray.trans (packet_period hm hc h₀ h k)

theorem anchored (hm : m ≠ 0) (hc : c ≠ 0) (h₀ : Positive σ₀)
    (h : Positive σ) (k : Positive τ) {x : Point} (hx : eval x σ = eval x τ) :
    Same m c σ₀ σ τ ↔ τ = σ :=
  same_iff_ray.trans (packet_anchored hm hc h₀ h k hx)

theorem normalized (hm : m ≠ 0) (hc : c ≠ 0) (h₀ : Positive σ₀)
    (h : Positive σ) (k : Positive τ) (he : avg σ = avg τ) :
    Same m c σ₀ σ τ ↔ τ = σ :=
  same_iff_ray.trans (packet_normalized hm hc h₀ h k he)

#print axioms complete
#print axioms ambiguity
#print axioms anchored
#print axioms normalized
end Readout
end ADM.Quantum.HalfFock.Oscillator.Profile
