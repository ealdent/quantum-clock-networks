import TensorCubicSmear

/-! # Fourier estimates including mixed creation and annihilation frequencies -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

/-- A bound on the sum of the annihilated frequencies controls the loss. -/
theorem Bump.detune (h : Bump s t f) (c : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S X B : ℝ, 0 ≤ S → 0 ≤ B → S ≤ X+2*B →
    ‖test s t c X f‖ * S^n ≤ C * (2+4*B)^n := by
  obtain ⟨C,hC,h1⟩ := h.bounded c
  obtain ⟨D,hD,h2⟩ := h.rapid c n
  refine ⟨C+D,by positivity,fun S X B hS hB hx => ?_⟩
  by_cases hs : S ≤ 2+4*B
  · exact mul_le_mul ((h1 _).trans (by linarith)) (pow_le_pow_left₀ hS hs _)
      (by positivity) (by positivity)
  have H : 0 < X := by linarith
  calc
    _ ≤ ‖test s t c X f‖ * (X*2)^n := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS (by linarith) _) (norm_nonneg _)
    _ = (‖test s t c X f‖ * X^n)*2^n := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul ((h2 X H).trans (by linarith)) (pow_le_pow_left₀
      (by norm_num) (by linarith) n) (by positivity) (by positivity)

theorem Bump.term (h : Bump s t f) (hc : c ≠ 0) (m j : ℕ) (hj : j ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S X B A : ℝ, 0 ≤ S → 0 ≤ B → S ≤ X+2*B → |A| ≤ S^j →
    ‖A * Fourier s t c f X j‖ * S^m ≤ C * (2+4*B)^(m+3) := by
  obtain ⟨C,hC,b⟩ := (h.stencil hc j).detune c (m+j)
  refine ⟨C,hC,fun S X B A hS hB hx ha => ?_⟩
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ S^j * ‖Fourier s t c f X j‖ * S^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) (by positivity)
    _ = ‖Fourier s t c f X j‖ * S^(m+j) := by rw [pow_add]; ring
    _ ≤ _ := (b _ _ _ hS hB hx).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.add_le_add_left hj m)) hC)

#print axioms Bump.detune
#print axioms Bump.term

end Window

end ADM.Quantum.HJ.TensorCubic
