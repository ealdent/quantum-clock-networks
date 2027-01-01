import GowdyArealSharpBand

/-! # A scalar clock packet independent of the fibre state

The finite band and scalar wavefunction can be chosen once for every
unit vector in every complex Hilbert space. The estimate concerns the
norm of the tail projection, so the corresponding probability is bounded
by the square of the tolerance.
-/
noncomputable section
namespace ADM.Gowdy.ArealSharp
open History MeasureTheory Real Filter Set ArealWindow
open scoped InnerProductSpace Topology ENNReal
set_option maxHeartbeats 940000
set_option maxRecDepth 2700

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {δ η : ℝ}

open ArealFourier

omit [CompleteSpace E] in
theorem event_tensor {S : Set ℝ} (hs : MeasurableSet S) (f : Weyl.H) (v : E) :
    event hs (tensor f v) = tensor (event hs f) v := by
  apply Lp.ext
  filter_upwards [event_ae hs (tensor f v), tensor_ae (event hs f) v,
    tensor_ae f v, event_ae hs f] with p h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₄]
  by_cases hp : p ∈ S
  · rw [indicator_of_mem hp, indicator_of_mem hp, h₃]
  rw [indicator_of_notMem hp, indicator_of_notMem hp, zero_smul]

theorem time_tensor {S : Set ℝ} (hs : MeasurableSet S) (f : Weyl.H) (v : E) :
    ‖event hs (ArealFourier.fourier.symm (tensor f v))‖ =
      ‖event hs (ArealFourier.fourier.symm f)‖ * ‖v‖ := by
  rw [inverse_tensor, event_tensor, tensor_norm, fourier_scalar]

theorem universal (hδ : 0 < δ) (hη : 0 < η) :
    ∃ K : ℝ, 1 < K ∧ ∃ f : Weyl.H, ‖f‖ = 1 ∧
      (∀ᵐ k ∂volume, k ∉ Ioo 1 K → f k = 0) ∧
      ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (v : H), ‖v‖ = 1 →
        ArealEnergy.Positive (tensor f v) ∧ ‖tensor f v‖ = 1 ∧
        (∀ᵐ k ∂volume, k ∉ Ioo 1 K → tensor f v k = 0) ∧
        ‖event (lastEvent δ) (ArealFourier.fourier.symm (tensor f v))‖ < η := by
  obtain ⟨K, hK, f, hn, hs, he⟩ := band (1:ℂ) norm_one hδ hη 1
  refine ⟨K, hK, f, hn, hs, ?_⟩
  intro H _ _ _ v hv
  have ht : ∀ᵐ k ∂volume, k ∉ Ioo 1 K → tensor f v k = 0 := by
    filter_upwards [hs, tensor_ae f v] with k hk h
    intro h'
    rw [h, hk h', zero_smul]
  refine ⟨?_, by rw [tensor_norm, hn, hv, one_mul], ht, ?_⟩
  · filter_upwards [ht] with k hk
    exact fun h => hk (fun h' => (not_lt.mpr (h.trans zero_le_one)) h'.1)
  rwa [time_tensor, hv, mul_one]

theorem sharp (v : E) (hv : ‖v‖ = 1) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ y : Kin E, ArealEnergy.Positive y ∧ ‖y‖ = 1 ∧
      ‖event (lastEvent δ) (ArealFourier.fourier.symm y)‖ < η ∧
      ∃ K : ℝ, 0 < K ∧ ∀ᵐ k ∂volume, k ∉ Icc 0 K → y k = 0 := by
  obtain ⟨K, hK, f, _, _, h⟩ := universal hδ hη
  obtain ⟨hp, hn, hs, he⟩ := h v hv
  refine ⟨tensor f v, hp, hn, he, K, zero_lt_one.trans hK, ?_⟩
  filter_upwards [hs] with k hk
  exact fun h' => hk fun hi => h' ⟨zero_le_one.trans hi.1.le, hi.2.le⟩

/-- A normalized momentum input realizing the accurate packet in just
one sign channel, at any fixed positive mass. -/
theorem sharp_input (v : E) (hv : ‖v‖ = 1) (hδ : 0 < δ) (hη : 0 < η)
    {m : ℝ} (hm : 0 < m) (σ : Bool) :
    ∃ x : Kin E, ‖x‖ = 1 ∧ ArealEnergy.encode (!σ) m x = 0 ∧
      ‖event (lastEvent δ) (ArealFourier.fourier.symm (ArealEnergy.encode σ m x))‖ < η ∧
      ∃ K : ℝ, 0 < K ∧
        ∀ᵐ k ∂volume, k ∉ Icc 0 K → ArealEnergy.encode σ m x k = 0 := by
  obtain ⟨y, hp, hn, he, hs⟩ := sharp v hv hδ hη
  refine ⟨ArealEnergy.decode σ m y, (ArealEnergy.decode_norm σ hm hp).trans hn, ?_, ?_⟩
  · simpa only [Bool.not_not] using ArealEnergy.encode_decode_other (!σ) hm y
  rw [ArealEnergy.encode_decode σ hm hp]
  exact ⟨he, hs⟩

#print axioms event_tensor
#print axioms time_tensor
#print axioms universal
#print axioms sharp
#print axioms sharp_input

end ADM.Gowdy.ArealSharp
