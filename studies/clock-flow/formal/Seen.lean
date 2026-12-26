import ClockFlow.Learn

/-! A vector that can be detected without much response from the
previous probes uses a definite amount of trace. -/
noncomputable section
namespace ClockFlow.NoisyRank
open Finset Real Module Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {T : End ℝ E} {r : ℝ} {a : ℕ → E} {n : ℕ}

namespace Covers
variable {b : E} {d : ℝ} (h : Covers r a n T)
include h

theorem detect (sig : ‖b‖ ≤ 1) (e : 0 ≤ d)
    (past : ∑ i ∈ range n, (inner ℝ (a i) b)^2 ≤ d) :
    r*(inner ℝ (a n) b)^2 ≤ (r+d)*inner ℝ (a n) (T (a n)) := by
  let m := inner ℝ (a n) b
  let c := r*m/(r+d)
  have p := h.pos
  have q := add_pos_of_pos_of_nonneg p e
  have w : (r+d)*c = r*m := mul_div_cancel₀ _ q.ne'
  have f := h.law (a n) (c • b)
  simp only [real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← mul_sum] at f
  have l := mul_le_mul_of_nonneg_left past (sq_nonneg c)
  have g : ‖b‖^2 ≤ 1 := by nlinarith [norm_nonneg b]
  have j : 0 ≤ r * inner ℝ (a n) (T (a n)) - c * (r*m) := by
    unfold m at *
    linear_combination f + l + (r*c^2)*g + c*w
  apply le_of_mul_le_mul_left _ p
  change r * (r*m^2) ≤ _
  linear_combination (r+d)*j - (r*m)*w

theorem drop (h₁ : ‖a n‖ ≤ 1) (h₂ : ‖b‖ ≤ 1) {q ε : ℝ}
    (p : 0 ≤ q) (e : 0 ≤ ε)
    (scale : r = ε*(ε+q))
    (level : q*(q+2*ε) ≤ (inner ℝ (a n) b)^2)
    (past : ∑ i ∈ range n, (inner ℝ (a i) b)^2 ≤ ε^2) :
    q^2 ≤ ‖T (a n)‖^2 / cost r T (a n) := by
  have k := h.detect h₂ (sq_nonneg _) past
  have v := h.pos
  have m : q*(q+ε) ≤ inner ℝ (a n) (T (a n)) := by
    apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg v (sq_nonneg ε))
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left level v.le) k)
    rw [scale]
    ring
  have f := le_trans (le_abs_self _) (abs_real_inner_le_norm (a n) (T (a n)))
  have w := f.trans (mul_le_of_le_one_left (norm_nonneg _) h₁)
  apply (le_div_iff₀ (h.price _)).mpr
  unfold cost
  apply le_trans _ (pow_le_pow_left₀ (h.positive _) w 2)
  rw [scale]
  have a0 := h.positive (a n)
  linear_combination (inner ℝ (a n) (T (a n)) + q*ε)*m

end Covers
end ClockFlow.NoisyRank
