import ConeWKBEvent

/-! # Exact volume dynamics, the oscillator limit and position readings

At fixed nonzero c the L² error decreases as 1/M uniformly on [1,T].
For unit envelopes the same rate holds for every measurable position
event under the actual normalized conditional laws. -/
noncomputable section
namespace ADM.Cone.Volume.WKB
open KG Set MeasureTheory Filter
set_option maxHeartbeats 1000000

variable {c k T M V : ℝ} {f : Field} {J K : ℝ → ℝ}

theorem mem_of_mass_one {u : ℝ → ℂ} (hu : Continuous u) (hn : mass u = 1) :
    MemLp u 2 (volume : Measure ℝ) := by
  apply (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr
  by_contra hn'
  rw [mass, integral_undef hn'] at hn
  exact zero_ne_one hn

theorem phase_mass (M c : ℝ) (f : Field) (V : ℝ) :
    mass (fun x => approx M c f (V,x)) = mass (fun x => f (V,x)) := by
  simp only [mass,approx,norm_mul,phase_norm,one_mul]

theorem phase_position (M c : ℝ) (f : Field) (V : ℝ) :
    Read.position (fun x => approx M c f (V,x)) = Read.position (fun x => f (V,x)) := by
  rw [Read.position, Read.position,phase_mass]
  simp only [approx,norm_mul,phase_norm,one_mul]

theorem Envelope.event_bound (h : Envelope c k T f) (b : Bounds T f J K)
    (hm : 0 < M) (hc : c ≠ 0) (hV : V ∈ Icc 1 T)
    (hn : mass (fun x => f (V,x)) = 1) (he : constant c T J K / M < 1) :
    0 < mass (fun x => exactWave M c k f (V,x)) ∧
    IsProbabilityMeasure (Read.position (fun x => exactWave M c k f (V,x))) ∧
    IsProbabilityMeasure (Read.position (fun x => f (V,x))) ∧
    ∀ S : Set ℝ, MeasurableSet S →
      |(Read.position (fun x => exactWave M c k f (V,x))).real S -
        (Read.position (fun x => f (V,x))).real S| ≤ 4 * (constant c T J K / M) := by
  have hcont : Continuous (fun x => f (V,x)) := by
    simp_rw [← extend_eq f hV.1]
    exact (extend_c2 h.smooth).continuous.comp (continuous_const.prodMk continuous_id)
  have hf := mem_of_mass_one hcont hn
  have hw : MemLp (fun x => approx M c f (V,x)) 2 (volume : Measure ℝ) :=
    hf.const_mul (phase M c V)
  have hu : MemLp (fun x => exactWave M c k f (V,x)) 2 (volume : Measure ℝ) := by
    have ha := (h.error_mem b hm hc hV).add hw
    rw [show error M c k f V + (fun x => approx M c f (V,x)) =
      fun x => exactWave M c k f (V,x) by ext x; simp [error]] at ha
    exact ha
  obtain ⟨hz,hs⟩ := position_stability hu hw ((phase_mass M c f V).trans hn)
    (h.L2_bound b hm hc hV) he
  rw [phase_position] at hs
  exact ⟨hz,position_probability hu hz,position_probability hf (by rw [hn]; norm_num),hs⟩

theorem position_tail {u : ℝ → ℂ} (hu : MemLp u 2 (volume : Measure ℝ))
    (hm : 0 < mass u) (r : ℝ) : (Read.position u).real (Ioi r) = tail u r := by
  rw [measureReal_def, position_apply hu hm measurableSet_Ioi, ENNReal.toReal_ofReal
    (div_nonneg (integral_nonneg fun x => sq_nonneg _) hm.le)]
  rfl

theorem Envelope.tail_bound (h : Envelope c k T f) (b : Bounds T f J K)
    (hi : MemLp (start f) 2 (volume : Measure ℝ))
    (hm : 0 < M) (hc : c ≠ 0) (hV : V ∈ Icc 1 T)
    (hn : mass (fun x => f (V,x)) = 1) (he : constant c T J K / M < 1) (r : ℝ) :
    |tail (fun x => exactWave M c k f (V,x)) r - tail (fun x => f (V,x)) r| ≤
      4 * (constant c T J K / M) := by
  obtain ⟨hz,_,_,hs⟩ := h.event_bound b hm hc hV hn he
  rw [← position_tail (h.exact_mem b hi hm hc hV) hz,
    ← position_tail (h.envelope_mem b hi hV) (by rw [hn]; norm_num)]
  exact hs _ measurableSet_Ioi

#print axioms Envelope.integral_bound
#print axioms Envelope.L2_bound
#print axioms Envelope.uniform
#print axioms Envelope.event_bound
#print axioms Envelope.tail_bound
end ADM.Cone.Volume.WKB
