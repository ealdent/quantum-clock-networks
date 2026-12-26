import ClockFlow.ModularChange

/-! Integrate against the spectral law of minus log modular operator.
A bound on its first moment, not its second, is sufficient. -/
noncomputable section
namespace ClockFlow.Broadcast
open Real MeasureTheory
variable {a b c x y z s t m : ℝ}

def toll (s : ℝ) := 2*|s| *(1+|s|/(2*π))

theorem nonnegative (s : ℝ) : 0 ≤ toll s := by unfold toll; positivity

theorem conversion (s : ℝ) :
    2*(|s/(2*π)|+(s/(2*π))^2)*(2*π)=toll s := by
  unfold toll
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2*π)]
  field_simp
  nlinarith [sq_abs s]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

structure Tomita (μ : Measure ℝ) : Prop where
  first : Integrable (fun x : ℝ => x) μ
  tail : Integrable (fun x : ℝ => exp (-x)) μ
  norm : (∫ x : ℝ, exp (-x) ∂μ) ≤ 1

def debit (μ : Measure ℝ) := ∫ x : ℝ, x ∂μ

theorem Tomita.mean (p : Tomita μ) :
    Integrable excess μ ∧ (∫ x, excess x ∂μ) ≤ debit μ := by
  have d := integrable_const (μ := μ) (1:ℝ)
  refine ⟨(p.tail.sub d).add p.first,?_⟩
  have i : Integrable (fun x : ℝ => exp (-x)-1) μ := p.tail.sub d
  unfold excess debit
  rw [integral_add i p.first,integral_sub p.tail d]
  simp [integral_const,Measure.real]
  all_goals linarith [p.norm]

theorem Tomita.motion (p : Tomita μ) (q : debit μ ≤ 2*π*m) (s : ℝ) :
    (∫ x, 2*(1-cos (s/(2*π)*x)) ∂μ) ≤ toll s*m := by
  let b := |s/(2*π)|+(s/(2*π))^2
  have j : Integrable (fun x => 2*(1-cos (s/(2*π)*x))) μ := by
    apply Integrable.of_bound (by fun_prop) 4
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [abs_le.mp (abs_cos_le_one (s/(2*π)*x)) |>.1,
      abs_le.mp (abs_cos_le_one (s/(2*π)*x)) |>.2]
  have t := integral_mono j (p.mean.1.const_mul (2*b)) (fun x => by
    have k := rapid (s/(2*π)) x
    change 2*(1-cos (s/(2*π)*x)) ≤ 2*b*excess x
    unfold b
    linarith)
  rw [integral_const_mul (2*b)] at t
  apply t.trans
  have h := mul_le_mul_of_nonneg_left (p.mean.2.trans q) (by unfold b; positivity : 0 ≤ 2*b)
  rwa [← mul_assoc,show 2*b*(2*π)=toll s from conversion _] at h

end ClockFlow.Broadcast
