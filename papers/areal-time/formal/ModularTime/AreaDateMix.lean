import ModularTime.AreaDateContacts

/-! Integrate the dual bound over arbitrary component distributions.
This proves optimality of the proposed allocations under the two separate budgets. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

open MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {u v : α → ℝ} {l m x y c p a b : ℝ}

structure Budget (μ : Measure α) (u v : α → ℝ) (a b : ℝ) : Prop where
  positive : ∀ᵐ i ∂μ, 0 ≤ u i ∧ 0 ≤ v i
  first : Integrable u μ
  second : Integrable (fun i => v i ^ 2) μ
  objective : Integrable (fun i => risk (u i+v i)) μ
  excitation : (∫ i, u i ∂μ) ≤ a
  action : (∫ i, v i ^ 2 ∂μ) ≤ b

theorem Budget.lower (h : Budget μ u v a b) (hl : 0 ≤ l) (hm : 0 ≤ m)
    {z : ℝ} (hz : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → z ≤ cost l m s t) :
    z ≤ (∫ i, risk (u i+v i) ∂μ)+l*a+m*b := by
  have hi : Integrable (fun i => risk (u i+v i)+l*u i) μ := h.objective.add (h.first.const_mul l)
  have he : (∫ _i, z ∂μ) ≤ ∫ i, risk (u i+v i) + l*u i + m*v i^2 ∂μ :=
    integral_mono_ae (integrable_const _) (hi.add (h.second.const_mul m))
      (h.positive.mono (fun i hi => hz _ _ hi.1 hi.2))
  rw [integral_add hi (h.second.const_mul m),integral_add h.objective (h.first.const_mul l),
    integral_const_mul,integral_const_mul,integral_const,measureReal_def,measure_univ,
    ENNReal.toReal_one,one_smul] at he
  linarith only [he,mul_le_mul_of_nonneg_left h.excitation hl,
    mul_le_mul_of_nonneg_left h.action hm]

theorem Contact.mixture (h : Contact x y c m)
    (hB : Budget μ u v (p*(y-c)) ((1-p)*x^2+p*c^2)) :
    (1-p)*risk x+p*risk y ≤ ∫ i, risk (u i+v i) ∂μ := by
  have he := hB.lower (line_pos h.pos).le h.nonneg.le
    (fun _ _ hs _ => h.dual hs _)
  linarith only [he,congrArg (p * ·) h.joint]

theorem Budget.single (h : Budget μ u v a (b^2)) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hz : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → cost l m a b ≤ cost l m s t) :
    risk (a+b) ≤ ∫ i, risk (u i+v i) ∂μ := by
  have he := h.lower hl hm hz
  unfold cost at he
  linarith only [he]

theorem Contact.single (h : Contact x y c m) (hB : Budget μ u v (y-b) (b^2))
    {k : ℝ} (hk : 0 ≤ k) (hk1 : k ≤ 1) (hb : k*b = c) :
    risk y ≤ ∫ i, risk (u i+v i) ∂μ := by
  have hu := hB.single (line_pos h.pos).le (mul_nonneg hk h.nonneg.le)
    (fun _ _ hs ht => h.extend hs ht hk hk1 hb)
  rwa [sub_add_cancel] at hu

theorem Budget.large (h : Budget μ u v a (b^2)) (hb : 0 < b) (hy : 1 ≤ a+b) :
    risk (a+b) ≤ ∫ i, risk (u i+v i) ∂μ := by
  let m := line (a+b)/(2*b)
  have hp := line_pos (show 0 < a+b by linarith)
  have hm : 0 ≤ m := by unfold m; positivity
  have he : 2*m*b = line (a+b) := by unfold m; field_simp
  apply h.single hp.le hm
  intro s t hs ht
  simpa only [add_sub_cancel_right] using top_contact hy hs ht hm he

end ModularTime.Gowdy.HistoryReader.Date
