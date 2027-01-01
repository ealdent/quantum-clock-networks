import SliceHardyEnergy

/-! # Smoothable packets inside any positive frequency band

Orbit averaging makes a packet strongly differentiable without spreading its
Fourier support. A nonempty band supplies a nonzero packet for sufficiently
short averages.
-/
noncomputable section
namespace ADM.Slice.Hardy
open Filter MeasureTheory Gowdy.Weyl
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1000000

open Set
variable {a b : ℝ} {x : Space}

/-- Frequency restriction to the complement of the specified band. -/
private def outside (a b : ℝ) : Space →L[ℂ] Shift.H :=
  let m : ℝ → ℂ := (Icc a b)ᶜ.indicator (fun _ => 1)
  let hm : Measurable m := measurable_const.indicator measurableSet_Icc.compl
  let hb : ∀ᵐ r ∂(volume : Measure ℝ), ‖m r‖ ≤ 1 := by
    filter_upwards with r
    by_cases h : r ∈ (Icc a b)ᶜ <;> simp [m,h]
  (ADM.Quantum.Sharp.multiply m hm hb).comp
    (fourier.toLinearIsometry.toContinuousLinearMap.comp embed.toContinuousLinearMap)

private theorem outside_iff :
    outside a b x = 0 ↔ Shift.Supported (Icc a b) (fourier (embed x)) := by
  let m : ℝ → ℂ := (Icc a b)ᶜ.indicator (fun _ => 1)
  have hm : Measurable m := measurable_const.indicator measurableSet_Icc.compl
  have hb : ∀ᵐ r ∂(volume : Measure ℝ), ‖m r‖ ≤ 1 := by
    filter_upwards with r
    by_cases h : r ∈ (Icc a b)ᶜ <;> simp [m,h]
  have he : ⇑(outside a b x) =ᵐ[volume] fun r => m r * fourier (embed x) r :=
    ADM.Quantum.Sharp.multiply_ae m hm hb (fourier (embed x))
  constructor
  · intro hx
    rw [hx] at he
    filter_upwards [he,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with r hr hz hn
    rw [show m r = 1 from indicator_of_mem (show r ∈ (Icc a b)ᶜ from hn) _,one_mul] at hr
    exact hr.symm.trans hz
  intro hp
  apply Lp.ext
  filter_upwards [he,hp,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with r hr hf hz
  rw [hr,hz]
  by_cases h : r ∈ Icc a b
  · rw [show m r = 0 from indicator_of_notMem (show r ∉ (Icc a b)ᶜ from not_not.mpr h) _,zero_mul]
    rfl
  rw [hf h,mul_zero]
  rfl

private theorem average_kernel {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {V : ℝ → Pair.Op E} (h : GroupLaw V) (L : E →L[ℂ] F) (y : E)
    (he : ∀ t, L (V t y) = 0) (δ : ℝ) : L (orbitAverage V y δ) = 0 := by
  have hc : Continuous (fun t => V t y) :=
    h.joint.comp (continuous_id.prodMk (continuous_const (y := y)))
  rw [orbitAverage,ContinuousLinearMap.map_smul_of_tower,
    ← L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 δ)]
  simp only [he,intervalIntegral.integral_zero,smul_zero]

theorem band_average (hp : Shift.Supported (Icc a b) (fourier (embed x))) (δ : ℝ) :
    Shift.Supported (Icc a b) (fourier (embed (orbitAverage flow x δ))) := by
  have he : ∀ t : ℝ, outside a b (flow t x) = 0 := by
    intro t
    rw [outside_iff]
    filter_upwards [fourier_flow t x,hp] with r hr hs hn
    rw [hr,hs hn,mul_zero]
  exact outside_iff.mp (average_kernel group (outside a b) x he δ)

/-- Compact Fourier packets in the strong domain, of nonzero norm. -/
theorem band_packet (ha : 0 ≤ a) (hab : a < b) :
    ∃ x w : Space, ‖x‖ ≠ 0 ∧ HasDerivAt (fun s => flow s x) w 0 ∧
      Shift.Supported (Icc a b) (fourier (embed x)) := by
  obtain ⟨ψ,hψ,hp⟩ := Shift.exists_localized hab
  have hm : fourier.symm ψ ∈ positive := by
    rw [mem_iff,LinearIsometryEquiv.apply_symm_apply]
    filter_upwards [hp] with r hr hn
    exact hr (fun h => (not_le_of_gt hn) (ha.trans h.1))
  let y : Space := ⟨fourier.symm ψ,hm⟩
  have hy : fourier (embed y) = ψ := fourier.apply_symm_apply _
  have hn : ‖y‖ ≠ 0 := by
    rw [← embed.norm_map y, ← fourier.norm_map (embed y),hy,hψ]
    exact one_ne_zero
  have ht := (orbitAverage_tendsto flow group.joint group.zero y).norm.eventually
    (eventually_ne_nhds hn)
  obtain ⟨δ,hδ⟩ := ht.exists
  refine ⟨orbitAverage flow y δ,_,hδ,orbitAverage_deriv flow group.joint group.add y δ 0,?_⟩
  exact band_average (by rwa [hy]) δ

#print axioms band_average
#print axioms band_packet
end ADM.Slice.Hardy
