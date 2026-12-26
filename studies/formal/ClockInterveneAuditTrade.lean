import Formal.ClockInterveneAuditResidual

/-! A weighted Landau–Pollak bound proved directly for the given input. Only the weight of the winning event on its projected branch is needed. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Filter
open scoped Classical
variable {I : Type}
variable [Fintype A]

theorem unnormalized {S E : Table A} (s : Positive S) (h : Positive E) :
    0 ≤ (weight S E).re := by
  have p : 0 ≤ (total S).re := by
    rw [total,re_sum]
    exact sum_nonneg fun _ _ => PairTest.diagonal _ s _
  rcases p.eq_or_lt with g|g
  · rw [zero_trace s g.symm]
    simp [weight]
  let t := (total S).re
  have a : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr g.ne'
  have b : State (fun x y => ((t⁻¹:ℝ):ℂ) * S x y) := by
    refine ⟨?_,scale_pos s (inv_nonneg.mpr p)⟩
    rw [total,← mul_sum,ofReal_inv,show ∑ i, S i i = (t:ℂ) from
      (real_trace s).symm,inv_mul_cancel₀ a]
  have z := positive_trace b h
  have e : weight (fun x y => ((t⁻¹:ℝ):ℂ) * S x y) E = ((t⁻¹:ℝ):ℂ) * weight S E := by
    simp only [weight,mul_assoc,mul_sum]
  rw [e,mul_re,ofReal_im,ofReal_re,zero_mul,sub_zero] at z
  exact nonneg_of_mul_nonneg_right z (inv_pos.mpr g)

theorem bounds {S E : Table A} (s : Positive S) (h : Binary E) :
    0 ≤ (weight S E).re ∧ (weight S E).re ≤ (total S).re := by
  refine ⟨unnormalized s h.yes,?_⟩
  have a := unnormalized s h.no
  have k : weight S (diagOne - E) = weight S diagOne - weight S E := by
    simp only [weight,Pi.sub_apply,mul_sub,sum_sub_distrib]
  have b : weight S diagOne = total S := by simp [weight,diagOne,total]
  rw [k,b,sub_re] at a
  exact sub_nonneg.mp a

/-- Use positivity of the event and its complement on two different
unnormalized inputs. The two terms involving the cross weight cancel. -/
theorem cancellation {f p q w a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (g : q ≤ f * (a*b))
    (j : 0 ≤ (1+a)^2*q - (1+a)*(a*(1+b))*w + (a*(1+b))^2*p)
    (k : 1^2*q - 1*(1+b)*w + (1+b)^2*p ≤ (1^2-2*1*(1+b))*f + (1+b)^2) :
    (1+b)*p + (1+a)*f ≤ (1+a)*(1+b) := by
  apply le_of_mul_le_mul_left _ (show 0 < a*(1+b) by positivity)
  linarith only [j,mul_le_mul_of_nonneg_left k (show 0 ≤ a*(1+a) by positivity),
    mul_le_mul_of_nonneg_left g (show 0 ≤ 1+a by positivity)]

variable [Fintype I] [Nonempty I]

theorem trade {R E : Table (I × A)} (s : State R) (h : Binary E)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (g : (weight (kept R) E).re ≤ rate R * (a*b)) :
    (1+b) * (weight R E).re + (1+a) * rate R ≤ (1+a)*(1+b) := by
  have j := (bounds (residual_positive s.gram (1+a) (a*(1+b))) h).1
  have k := (bounds (residual_positive s.gram 1 (1+b)) h).2
  rw [residual_weight] at j
  rw [residual_weight,residual_trace s] at k
  exact cancellation ha hb g j k
end Filter
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
