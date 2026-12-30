import TensorCubicEdgeCone

/-! # Any surviving endpoint component through order two prevents a Hilbert limit -/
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

namespace Edge
open Scan
variable {r : ℝ}

theorem approximation (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (s t : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Triple, Comparable T →
      ‖rest s t c f n T * T.sum - T.prod * (top c f n T t - top c f n T s)‖ *
        T.sum ≤ C * T.prod := by
  obtain ⟨C,hC,b⟩ := rest_decay hf hc s t (n+1)
  refine ⟨expense c f n t + expense c f n s + C,
    add_nonneg (add_nonneg (expense_nonneg ..) (expense_nonneg ..)) hC,fun T h => ?_⟩
  have hp := T.positive
  have hr := b T h.unit
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at hr
  have he : rest s t c f n T * T.sum - T.prod * (top c f n T t - top c f n T s) =
      (boundary c f n T t - T.prod * top c f n T t) -
      (boundary c f n T s - T.prod * top c f n T s) + rest s t c f (n+1) T := by
    rw [rest_step hf hc]
    ring
  rw [he,add_mul,add_mul]
  apply (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) hp.le).trans
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add (expense_bound h _ _ _ _) (expense_bound h _ _ _ _)) hr

theorem lower_rest (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (s t : ℝ) (n : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ T : Triple, Comparable T → R ≤ T.sum →
      δ ≤ ‖top c f n T t - top c f n T s‖ →
      δ/2 * T.prod ≤ ‖rest s t c f n T‖ * T.sum := by
  obtain ⟨C,hC,b⟩ := approximation hf hc s t n
  refine ⟨2*C/δ,fun T h hR he => ?_⟩
  have hp := T.prod_pos
  have hs := T.positive
  have hh := b T h
  have hV : ‖rest s t c f n T * T.sum - T.prod * (top c f n T t - top c f n T s)‖ ≤
      δ/2*T.prod := by
    apply (mul_le_mul_iff_left₀ hs).mp
    apply hh.trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [(div_le_iff₀ hδ).mp hR]) hp.le
  have hA := abs_le.mp ((abs_norm_sub_norm_le
    (rest s t c f n T * T.sum) ((T.prod:ℂ)*(top c f n T t - top c f n T s))).trans hV)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hs,abs_of_pos hp] at hA
  linarith only [hA.1,mul_le_mul_of_nonneg_left he hp.le]

#print axioms approximation
#print axioms lower_rest

end Edge

end Window

end ADM.Quantum.HJ.TensorCubic
