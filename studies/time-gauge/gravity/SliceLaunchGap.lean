import SliceLaunchGapSpeed

/-! # Equal initial rates on different slots separate in every short time interval -/
noncomputable section
namespace ADM.Slice.LaunchRate
open Filter Set Quantum
open Quantum.TorusAtlas (Atlas Gauge Ball)
open Quantum.TorusAtlas.Homogeneous (datum datum_eq Pure)
open Quantum.Motion (Launch)
open TorusSpace (R eval)
open Real (exp)
open scoped Topology
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {s c a p p₁ p₂ T ε T₁ ε₁ T₂ ε₂ : ℝ} {j j₁ j₂ : Fin 5} {u : Atlas s c}
  {γ γ₁ γ₂ : ℝ → TorusAtlas.State}

open TorusModuli (basis matrix)
open TorusAtlas (shearUnit)
open TorusAtlas.Homogeneous (scale_exact signal)
open Multi (spatialProbe)
variable {t D : ℝ}

theorem spatial_signal (q : Launch u a j p T ε γ) (b : Gauge u) (x : X)
    (ht : |t| ≤ T) (k : Fin 5) :
    spatialProbe (matrix (Pi.single k 1)) ((Einstein.segmentFrame b (Signal.segment q)).g (t,x)) =
      exp (2*(s+t)) * signal u γ k t := by
  have hB (i l : I) : basis k i l = matrix (Pi.single k 1) i l • (1:R) := rfl
  rw [Multi.probe_at q b x ht,Signal.mix_avg q b x hB,Fiber.clipped_eq ht,
    signal, Quantum.TorusAtlas.Homogeneous.reading,scale_exact (q.clock.inside _ (q.inside ht)),
    q.segment.scale ht,mul_div_cancel₀ _ (Real.exp_pos _).ne']

variable (q₁ : Launch u a j₁ p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j₂ p₂ T₂ ε₂ γ₂)
include q₁ q₂

/-- The first marked shear distinguishes these two paths on both sides of time zero. -/
theorem slot_gap (b : Gauge u) (hne : j₁ ≠ j₂) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, signal u γ₁ j₁ t ≠ signal u γ₂ j₁ t := by
  have hd := (q₁.clock.signal_deriv j₁ q₁.clock.start).sub
    (q₂.clock.signal_deriv j₁ q₂.clock.start)
  have hz : u.velocity (γ₂ 0) (shearUnit j₁) = 0 := by
    rw [speed q₂ b,if_neg hne,mul_zero]
  rw [hz,sub_zero] at hd
  filter_upwards [hd.tendsto_slope_zero.eventually (lt_mem_nhds (velocity_pos q₁))]
    with t ht
  intro he
  simp only [Pi.sub_apply,zero_add,initial_signal q₁,initial_signal q₂,he,sub_self,
    smul_zero,lt_self_iff_false] at ht

theorem metric_gap (b : Gauge u) (hne : j₁ ≠ j₂) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ (b₁ b₂ : Gauge u) (x y : X),
      (Einstein.segmentFrame b₁ (Signal.segment q₁)).g (t,x) ≠
        (Einstein.segmentFrame b₂ (Signal.segment q₂)).g (t,y) := by
  have ht : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < min T₁ T₂ :=
    continuousAt_id.abs.eventually (gt_mem_nhds (by
      simpa using lt_min q₁.duration q₂.duration))
  filter_upwards [slot_gap q₁ q₂ b hne, ht.filter_mono nhdsWithin_le_nhds] with t hs h
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h.le
  intro b₁ b₂ x y he
  have he' := congrArg (spatialProbe (matrix (Pi.single j₁ 1))) he
  rw [spatial_signal q₁ b₁ x h₁,spatial_signal q₂ b₂ y h₂] at he'
  exact hs (mul_left_cancel₀ (Real.exp_pos _).ne' he')

theorem gap (b : Gauge u) (hneq : j₁ ≠ j₂ ∨ p₁ ≠ p₂) (heq : |p₁| = |p₂|) (hD : 0 < D) :
    ∃ t : ℝ, 0 < t ∧ t ≤ D ∧
      (Einstein.segmentFrame b (Signal.segment q₁)).g (t,0) ≠
        (Einstein.segmentFrame b (Signal.segment q₂)).g (t,0) := by
  have hg := (metric_gap q₁ q₂ b (slots_ne q₁ q₂ b hneq heq)).filter_mono (nhdsGT_le_nhdsNE _)
  apply Eventually.exists (f := 𝓝[>] (0:ℝ))
  filter_upwards [hg,self_mem_nhdsWithin,(eventually_lt_nhds hD).filter_mono nhdsWithin_le_nhds]
    with t hgt hpos hlt
  exact ⟨hpos,hlt.le,hgt b b 0 0⟩

#print axioms spatial_signal
#print axioms slot_gap
#print axioms metric_gap
#print axioms gap

end ADM.Slice.LaunchRate
