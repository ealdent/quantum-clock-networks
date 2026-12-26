import ClockFlow.MomentBound

/-! A nonzero value survives localization even for a signed density.
On the region with opposite sign the peak is uniformly smaller. -/
noncomputable section
namespace ClockFlow.Support
open MeasureTheory
variable {f Q : ℝ → ℝ} {p β c : ℝ}

theorem avoid (hf : Continuous f) (hQ : Continuous Q) (hp : 0 < f p)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, x ≠ p → Q x < 1) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ 0 → Q x ≤ c := by
  let A := Set.Icc (0:ℝ) 1 ∩ {x | f x ≤ 0}
  by_cases e : A.Nonempty
  · have a : IsCompact A := isCompact_Icc.inter_right (isClosed_le hf continuous_const)
    obtain ⟨x,hx,he⟩ := a.exists_isMaxOn e hQ.continuousOn
    have d : x ≠ p := fun z => hp.not_ge (z ▸ (show f x ≤ 0 from hx.2))
    exact ⟨max 0 (Q x),le_max_left _ _,max_lt zero_lt_one (h x hx.1 d),
      fun y hy lo => le_max_of_le_right (he ⟨hy,lo⟩)⟩
  exact ⟨0,le_rfl,zero_lt_one,fun y hy lo => False.elim (e ⟨y,hy,lo⟩)⟩

def bump (f Q : ℝ → ℝ) (β x : ℝ) := max (Q x-β) 0 * |f x|

theorem localize {q y : ℝ} (c0 : 0 ≤ c) (cb : c ≤ β)
    (range : y ≠ 0 → 0 ≤ q ∧ q ≤ 1) (sign : y ≤ 0 → q ≤ c) (k : ℕ) :
    β^k * (max (q-β) 0 * |y|) ≤ q^k*y + c^k * |y| := by
  by_cases z : y = 0
  · simp [z]
  obtain ⟨p,e⟩ := range z
  have pos := c0.trans cb
  rcases le_total y 0 with l|l
  · have r := sign l
    rw [abs_of_nonpos l,max_eq_right (sub_nonpos.mpr (r.trans cb))]
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p r k) (neg_nonneg.mpr l)]
  rw [abs_of_nonneg l]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (pow_nonneg c0 _) l)
  rcases le_total q β with n|n
  · rw [max_eq_right (sub_nonpos.mpr n),zero_mul,mul_zero]
    exact mul_nonneg (pow_nonneg p _) l
  exact mul_le_mul (pow_le_pow_left₀ pos n k)
    (mul_le_of_le_one_left l (max_le (by linarith) zero_le_one))
    (mul_nonneg (le_max_right _ _) l) (pow_nonneg p _)

theorem lower (hf : Continuous f) (hQ : Continuous Q) (c0 : 0 ≤ c) (cb : c ≤ β)
    (q : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≠ 0 → 0 ≤ Q x ∧ Q x ≤ 1)
    (sign : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ 0 → Q x ≤ c) (k : ℕ) :
    β^k * (∫ x in (0:ℝ)..1, bump f Q β x) ≤
    (∫ x in (0:ℝ)..1, Q x ^ k * f x) + c^k * (∫ x in (0:ℝ)..1, |f x|) := by
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (((hQ.pow k).mul hf).intervalIntegrable 0 1)
      ((continuous_const.mul hf.abs).intervalIntegrable 0 1)]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact Continuous.intervalIntegrable (by unfold bump; fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  intro x hx
  exact localize c0 cb (q x hx) (sign x hx) k

end ClockFlow.Support
