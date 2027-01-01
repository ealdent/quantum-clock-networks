import ModularTime.AreaDateLine

/-! The test frequency can be chosen anew at each speed. A common affine bound
survives averaging even when the individual speeds have no finite second moment. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

open MeasureTheory
variable {b s p : ℝ}

def Trial (p s : ℝ) := ∀ x ∈ interiorBand, scaleSq x*p ≤ scaleSq x*(sin x)^2+s^2
def lineAt (b s : ℝ) := height b + 2*halfSlope b*s

theorem choose_frequency (hb : b ∈ interiorBand) (hs : 0 < s) :
    ∃ x ∈ interiorBand, halfSlope b*scaleSq x = s := by
  let f := fun x : ℝ => halfSlope b*x^2-s*cos x^2
  have hn : Continuous f := by unfold f; fun_prop
  have hp := half_positive hb
  have h0 : 0 ∈ Set.Ioo (f 0) (f (π/2)) := by
    simp only [f,cos_pi_div_two,cos_zero,Set.mem_Ioo]
    constructor
    · linarith
    · have h := mul_pos hp (sq_pos_of_pos (half_pos pi_pos))
      linarith
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo (half_pos pi_pos).le hn.continuousOn h0
  have hc := cosine_pos hx
  refine ⟨x,hx,?_⟩
  rw [scaleSq,← mul_div_assoc,div_eq_iff (sq_pos_of_pos hc).ne']
  exact sub_eq_zero.mp he

theorem Trial.affine (h : Trial p s) (hs : 0 ≤ s) (hb : b ∈ interiorBand) :
    p ≤ lineAt b s := by
  have hq := half_positive hb
  apply le_of_forall_pos_le_add
  intro ε hε
  let t := s+ε/(2*halfSlope b)
  have ht : s < t := lt_add_of_pos_right _ (by positivity)
  obtain ⟨x,hx,he⟩ := choose_frequency hb (hs.trans_lt ht)
  have h1 : scaleSq x*p ≤ scaleSq x*(sin x)^2+t^2 :=
    (h x hx).trans (add_le_add_left (pow_le_pow_left₀ hs ht.le 2) _)
  have h2 : lineAt b s+ε = height b+2*halfSlope b*t := by
    unfold lineAt t
    field_simp
    ring
  rw [h2,← he]
  rw [← he] at h1
  have h3 := tangent hb hx
  unfold dual at h3
  have h4 : 0 < scaleSq x := by
    have := left_pos hx
    have := cosine_pos hx
    unfold scaleSq
    positivity
  apply le_of_mul_le_mul_left _ h4
  linarith only [h1,mul_le_mul_of_nonneg_left h3 h4.le]

theorem trial_mean {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {P D : α → ℝ} (hb : b ∈ interiorBand)
    (h : ∀ᵐ i ∂μ, Trial (P i) (D i) ∧ 0 ≤ D i)
    (hp : Integrable P μ) (hd : Integrable D μ) (hs : (∫ i, D i ∂μ) ≤ s) :
    (∫ i, P i ∂μ) ≤ lineAt b s := by
  have hi : Integrable (fun i => height b+2*halfSlope b*D i) μ :=
    (integrable_const _).add (hd.const_mul _)
  refine (integral_mono_ae hp hi (h.mono fun _ hi => hi.1.affine hi.2 hb)).trans ?_
  rw [integral_add (integrable_const _) (hd.const_mul _),integral_const_mul,
    integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hs (by have := half_positive hb; positivity)) _

end ModularTime.Gowdy.HistoryReader.Date
