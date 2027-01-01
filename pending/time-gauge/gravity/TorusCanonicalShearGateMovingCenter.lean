import TorusCanonicalShearGateFan

/-! # Husimi localization when the physical kick varies with Planck's parameter -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Shear
open Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
open LatticeCharge (Site)
open TorusQuantum (Mode)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
variable {S : Finset Site} {η : ℝ} {U : Set Labels}


theorem moving_source {z : Mode S → ℂ} {z' : ℝ → Mode S → ℂ}
    (hu : Fits z U) (hz : Tendsto z' (𝓝[>] 0) (𝓝 z)) (hη : 0 < η) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (f : Labels → ℝ) (hf : Measurable f)
      (hb : ∀ y, |f y| ≤ 1), (∀ y, Real.sqrt h • y ∈ U → f y = 0) →
      (⟪source (z' h) h, operator f hf hb (source (z' h) h)⟫_ℂ).re ≤ η := by
  obtain ⟨δ,hδ,hu'⟩ := hu
  have ht := (tail_decay S (half_pos hδ)).comp (rounds_tend (q := 1) (by decide))
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hη),
    (Metric.tendsto_nhds.mp hz (δ/2) (half_pos hδ))] with h hh he hc f hf hb he'
  have h₁ (y : Labels) (hy : ‖z' h - y ∘ embed S‖ < δ/2) : y ∈ U := by
    apply hu'
    rw [dist_comm,dist_eq_norm] at hc
    exact (norm_sub_le_norm_sub_add_norm_sub _ (z' h) _).trans_lt
      ((add_lt_add hc hy).trans_eq (add_halves δ))
  let r := δ/2 * Real.sqrt (rounds 1 h : ℝ)
  have hp : 1 ≤ Ray.penalty S (rounds 1 h) := by
    apply one_le_pow₀
    linarith [Nat.cast_nonneg (α := ℝ) (rounds 1 h)]
  have hn : 0 ≤ tail (S := S) 0 r := by
    apply MeasureTheory.integral_nonneg
    exact fun x => mul_nonneg (by unfold far;split <;> norm_num) (Real.exp_pos _).le
  refine le_trans ?_ ((le_mul_of_one_le_left hn hp).trans (le_of_lt he))
  rw [tail_translate _ (center (z' h) h), tail, ← Ray.insert_diagonal _ (far_measurable _ _)
    (far_bound _ _)]
  exact operator_mono _ _ _ _ _ (dominates (half_pos hδ) h₁ hh (by decide : 0 < 1) hb he')
    (source (z' h) h)

theorem moving_seat (j : Fin 5) {z : ℂ} {z' : ℝ → ℂ} (hz : Tendsto z' (𝓝[>] 0) (𝓝 z)) :
    Localized (label j z) (fun h => ADM.Quantum.Sharp.seat j
      (ADM.Quantum.Sharp.vector (amplitude (z' h) h))) := by
  refine ⟨?_,?_⟩
  · intro h _
    rw [LinearIsometry.norm_map,ADM.Quantum.Sharp.vector,AntiWick.coherent_norm]
  intro U hU η hη
  obtain ⟨S,hs⟩ := exists_fits hU
  have hv : Tendsto (fun h => label j (z' h) ∘ embed S) (𝓝[>] 0) (𝓝 (label j z ∘ embed S)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases hi : embed S i = Sum.inl j
    · simp only [Function.comp_apply,label]
      rw [hi]
      simpa only [Pi.single_eq_same] using hz
    · simp only [Function.comp_apply,label,Pi.single_eq_of_ne hi]
      exact tendsto_const_nhds
  filter_upwards [moving_source hs hv hη] with h he f hf hb _ _ hmiss
  rw [ADM.Slice.Kick.seat_source S]
  exact he f hf hb hmiss

#print axioms moving_seat
end ADM.Quantum.AntiWick.Infinite.Packet.Shear
