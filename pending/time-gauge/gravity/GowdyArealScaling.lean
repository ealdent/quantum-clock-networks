import GowdyArealScalingBase

/-! # Exact time and bandwidth scaling for positive-energy clocks

Once the tolerable error probability is fixed, a single unit-time packet
suffices. Changing the desired time radius to δ divides its energy cutoff
by δ, with the same error probability. -/

noncomputable section
namespace ADM.Gowdy.ArealScaling
open Filter History MeasureTheory ArealEnergy ArealFourier ArealWindow
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {a : ℝ}
variable {K δ η : ℝ}

theorem positive_dilate (ha : 0 < a) {x : Kin E} (hx : Positive x) :
    Positive (dilate a x) := by
  filter_upwards [dilate_ae ha x,scale_ae ha hx] with k h₁ h₂
  intro hk
  rw [h₁,h₂ (mul_nonpos_of_nonneg_of_nonpos ha.le hk),smul_zero]

theorem band_dilate (ha : 0 < a) {x : Kin E}
    (hx : ∀ᵐ k ∂volume, k ∉ Set.Icc 0 K → x k = 0) :
    ∀ᵐ k ∂volume, k ∉ Set.Icc 0 (K/a) → dilate a x k = 0 := by
  filter_upwards [dilate_ae ha x,scale_ae ha hx] with k h₁ h₂
  intro hk
  have hn : a*k ∉ Set.Icc 0 K := by
    intro h
    exact hk ⟨(mul_nonneg_iff_of_pos_left ha).mp h.1,
      (le_div_iff₀ ha).mpr ((mul_comm k a).trans_le h.2)⟩
  rw [h₁,h₂ hn,smul_zero]

variable [CompleteSpace E]

theorem time_event_dilate (ha : 0 < a) {S : Set ℝ} (hS : MeasurableSet S) (x : Kin E) :
    ‖event hS (fourier.symm (dilate a x))‖ =
      ‖event (hS.preimage (show Measurable (fun q : ℝ => a*q) from
        measurable_const.mul measurable_id)) (fourier.symm x)‖ := by
  have hm : Measurable (fun q : ℝ => a*q) := measurable_const.mul measurable_id
  have he := congrArg (fun μ : Measure ℝ => μ S) (time_law_dilate ha x)
  dsimp only at he
  rw [law_apply hS,Measure.map_apply hm hS,law_apply (hS.preimage hm)] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp he)

theorem tail_dilate (ha : 0 < a) (δ : ℝ) (x : Kin E) :
    ‖event (lastEvent (a*δ)) (fourier.symm (dilate a x))‖ =
      ‖event (lastEvent δ) (fourier.symm x)‖ := by
  have he : (fun q : ℝ => a*q) ⁻¹' {q : ℝ | a*δ ≤ |q|} = {q : ℝ | δ ≤ |q|} := by
    ext q
    change a*δ ≤ |a*q| ↔ δ ≤ |q|
    rw [abs_mul,abs_of_pos ha,mul_le_mul_iff_right₀ ha]
  simpa only [he] using time_event_dilate ha (lastEvent (a*δ)) x

/-- Feasibility at time radius δ and energy cutoff K depends exactly on
the product Kδ and the failure target. -/
def Attainable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (K δ η : ℝ) : Prop :=
  ∃ x : Kin E, Positive x ∧ ‖x‖ = 1 ∧
    (∀ᵐ k ∂volume, k ∉ Set.Icc 0 K → x k = 0) ∧
    ‖event (lastEvent δ) (fourier.symm x)‖ < Real.sqrt η

theorem Attainable.rescale (ha : 0 < a) (h : Attainable E K δ η) :
    Attainable E (K/a) (a*δ) η := by
  obtain ⟨x,hp,hn,hK,ht⟩ := h
  exact ⟨dilate a x,positive_dilate ha hp,(dilate_norm ha x).trans hn,
    band_dilate ha hK,(tail_dilate ha δ x).trans_lt ht⟩

theorem attainable_iff (hδ : 0 < δ) :
    Attainable E K δ η ↔ Attainable E (K*δ) 1 η := by
  constructor
  · intro h
    simpa only [div_inv_eq_mul,inv_mul_cancel₀ hδ.ne'] using h.rescale (inv_pos.mpr hδ)
  · intro h
    simpa only [mul_div_cancel_right₀ _ hδ.ne',mul_one] using h.rescale hδ

/-- The same starting packet, independently of the desired radius. -/
theorem scaled_pulse (hη : 0 < η) :
    ∃ (C : ℝ) (x : Weyl.H), 0 < C ∧ Positive x ∧ ‖x‖ = 1 ∧
      ∀ δ : ℝ, 0 < δ →
        Positive (dilate δ x) ∧ ‖dilate δ x‖ = 1 ∧
        (∀ᵐ k ∂volume, k ∉ Set.Icc 0 (C/δ) → dilate δ x k = 0) ∧
        ‖event (lastEvent δ) (fourier.symm (dilate δ x))‖ < Real.sqrt η := by
  obtain ⟨x,hp,hn,ht,C,hC,hK⟩ :=
    ArealSharp.sharp (1 : ℂ) norm_one zero_lt_one (Real.sqrt_pos.mpr hη)
  refine ⟨C,x,hC,hp,hn,fun δ hδ => ⟨positive_dilate hδ hp,(dilate_norm hδ x).trans hn,
    band_dilate hδ hK,?_⟩⟩
  simpa only [mul_one] using (tail_dilate hδ 1 x).trans_lt ht

theorem pulse (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      ∃ f : Weyl.H, Positive f ∧ ‖f‖ = 1 ∧
        (∀ᵐ k ∂volume, k ∉ Set.Icc 0 (C/δ) → f k = 0) ∧
        ‖event (lastEvent δ) (fourier.symm f)‖ < Real.sqrt η := by
  obtain ⟨C,x,hC,_,_,h⟩ := scaled_pulse hη
  exact ⟨C,hC,fun δ hδ => ⟨dilate δ x,h δ hδ⟩⟩

#print axioms positive_dilate
#print axioms band_dilate
#print axioms time_event_dilate
#print axioms tail_dilate
#print axioms Attainable
#print axioms Attainable.rescale
#print axioms attainable_iff
#print axioms scaled_pulse
#print axioms pulse

end ADM.Gowdy.ArealScaling
