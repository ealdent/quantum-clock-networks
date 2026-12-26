import ClockFlow.Bilateral

/-! Quantitative anchoring of both calibrated probes at the same
basis vector. Their two overlaps multiply to the observed signal. -/
noncomputable section
namespace ClockFlow.Arrow
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] E} {a b x y : E} {i j k : ℤ}

theorem clock.unit (h : clock U x) : ‖x‖ = 1 := by
  simpa only [origin] using (Orthonormal.norm_eq_one h 0)

theorem clock.joint (h : clock U x) (i : ℤ) :
    ‖tick U i a - tick U i x‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ x a + 1 := by
  rw [norm_sub_sq_real,translate,fixed_norm,fixed_norm,real_inner_comm,h.unit,one_pow]

variable [CompleteSpace E]

structure Axis (U : E ≃ₗᵢ[ℝ] E) (a b : E) : Prop where
  quiet : silent U a b
  left : ‖a‖ ≤ 1
  right : ‖b‖ ≤ 1
  signal : 0 < inner ℝ b a

namespace Axis
variable (s : Axis U a b)
include s

theorem nonzero : fresh U a ≠ 0 := s.quiet.nonzero s.signal.ne'

theorem basis : clock U (hand U a) := exhibit s.nonzero

theorem product :
    inner ℝ (hand U a) a * inner ℝ (hand U a) b = inner ℝ b a := by
  rw [hand_anchor s.nonzero,real_inner_comm b,hand_response s.quiet,
    mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr s.nonzero)]

theorem range :
    inner ℝ b a ≤ inner ℝ (hand U a) a ∧ inner ℝ b a ≤ inner ℝ (hand U a) b := by
  constructor
  · rw [hand_anchor s.nonzero]
    exact (le_abs_self _).trans (s.quiet.bound.trans
      (mul_le_of_le_one_left (norm_nonneg _) s.right))
  have d := s.product
  rw [hand_anchor s.nonzero] at d
  have j : 0 < inner ℝ (hand U a) b :=
    pos_of_mul_pos_right (d.symm ▸ s.signal) (norm_nonneg _)
  exact d ▸ mul_le_of_le_one_left j.le (fresh_le.trans s.left)

theorem together (i : ℤ) :
    ‖tick U i a-tick U i (hand U a)‖ ^ 2 +
    ‖tick U i b-tick U i (hand U a)‖ ^ 2 ≤ 4*(1-Real.sqrt (inner ℝ b a)) := by
  rw [s.basis.joint,s.basis.joint]
  obtain ⟨l,r⟩ := s.range
  have k : 2*Real.sqrt (inner ℝ b a) ≤ inner ℝ (hand U a) a+inner ℝ (hand U a) b := by
    nlinarith [s.product,s.signal,Real.sq_sqrt s.signal.le,
      sq_nonneg (inner ℝ (hand U a) a - inner ℝ (hand U a) b)]
  nlinarith [s.left,s.right,norm_nonneg a,norm_nonneg b]

theorem unique (e : inner ℝ b a = 1) : a = hand U a ∧ b = hand U a := by
  have d := s.together 0
  rw [e,Real.sqrt_one,origin,origin,origin] at d
  constructor
  · exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖b-hand U a‖]))
  · exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖a-hand U a‖]))

end Axis
end ClockFlow.Arrow
