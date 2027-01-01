import SliceMultiVacuumBase

/-! # Pointwise separation by the spatial metric on the two unshifted launches -/
noncomputable section
namespace ADM.Slice.Multi
open Pair
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
open Quantum.Motion.Readout (pointer speed_pos)
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {s c a p T ε p₁ T₁ ε₁ p₂ T₂ ε₂ r t : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ γ₁ γ₂ : ℝ → Quantum.TorusAtlas.State}

/-- A fixed spatial contraction at a single spacetime event. -/
def spatialProbe (C : Tensor ℝ) (G : V →L[ℝ] V →L[ℝ] ℝ) :=
  ∑ i, ∑ k, C i k * G (tiltAxis (some i)) (tiltAxis (some k))

theorem probe_at (q : Launch u a j p T ε γ) (b : Gauge u) (x : X)
    (ht : |t| ≤ T) (C : Tensor ℝ) :
    spatialProbe C ((Einstein.segmentFrame b (Signal.segment q)).g (t,x)) =
      Signal.mix b γ T x C t := by
  simp only [Signal.mix,Fiber.covSignal,Fiber.clipped_eq ht]
  rfl

theorem probe_scale (q : Launch u a j p T ε γ) (b : Gauge u) (x : X)
    (ht : |t| ≤ T) :
    spatialProbe Signal.third ((Einstein.segmentFrame b (Signal.segment q)).g (t,x)) =
      Real.exp (2*(s+t)) := by
  rw [probe_at q b x ht,Signal.mix_third q,Signal.size,Fiber.clipped_eq ht]

theorem probe_shear (q : Launch u a j p T ε γ) (b : Gauge u) (x : X)
    (ht : |t| ≤ T) :
    spatialProbe (Signal.weight a j) ((Einstein.segmentFrame b (Signal.segment q)).g (t,x)) =
      Real.exp (2*(s+t)) * pointer u a γ j t := by
  rw [probe_at q b x ht,Signal.mix_weight q,Signal.value_at ht,Signal.size,Fiber.clipped_eq ht]

variable (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)

/-- Quantitative separation in either direction from the launch.
The two spatial points and the two choices of gauge may be independent. -/
theorem spatial_gap (b₁ b₂ : Gauge u) (hs : Distinct.Separated q₁ q₂) (x y : X)
    (ht : |t| ≤ min T₁ T₂) :
    Real.exp (2*(s+t)) * (Quantum.Motion.Readout.speed u a j p₁ * (|t|/2)) ≤
      |spatialProbe (Signal.weight a j) ((vacuum q₁ q₂ b₁ false).g (t,x)) -
       spatialProbe (Signal.weight a j) ((vacuum q₁ q₂ b₂ true).g (t,y))| := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht
  rw [vacuum,vacuum,probe_shear q₁ b₁ x h₁,probe_shear q₂ b₂ y h₂,← mul_sub,
    abs_mul,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [show |t| / 2 = |t| - |t|/2 by ring]
  exact Distinct.candidate_gap hs (Signal.radius_pos q₁) h₁ h₂

theorem metric_ne_both (b₁ b₂ : Gauge u) (hs : Distinct.Separated q₁ q₂) (x y : X)
    (hn : t ≠ 0) (ht : |t| ≤ min T₁ T₂) :
    (vacuum q₁ q₂ b₁ false).g (t,x) ≠ (vacuum q₁ q₂ b₂ true).g (t,y) := by
  intro he
  have hg := spatial_gap q₁ q₂ b₁ b₂ hs x y ht
  rw [he,sub_self,abs_zero] at hg
  exact (mul_pos (Real.exp_pos _) (mul_pos (speed_pos (Signal.radius_pos q₁) q₁.clock)
    (half_pos (abs_pos.mpr hn)))).not_ge hg

/-- Even allowing two observation times, equal components in the marked
coordinates at two points force both times to be the initial time. -/
theorem coincident_times (b₁ b₂ : Gauge u) (hs : Distinct.Separated q₁ q₂) (x y : X)
    (hr : |r| ≤ T₁) (ht : |t| ≤ T₂)
    (he : (vacuum q₁ q₂ b₁ false).g (r,x) = (vacuum q₁ q₂ b₂ true).g (t,y)) :
    r = 0 ∧ t = 0 := by
  have ha := congrArg (spatialProbe Signal.third) he
  rw [vacuum,vacuum,probe_scale q₁ b₁ x hr,probe_scale q₂ b₂ y ht] at ha
  have hr' : r = t := by linarith only [Real.exp_injective ha]
  subst r
  have hz : t = 0 := by
    by_contra hn
    exact metric_ne_both q₁ q₂ b₁ b₂ hs x y hn (le_min hr ht) he
  exact ⟨hz,hz⟩

theorem metric_ne (b : Gauge u) (hs : Distinct.Separated q₁ q₂) (x : X)
    (ht : 0 < t) (hm : t ≤ min T₁ T₂) :
    (vacuum q₁ q₂ b false).g (t,x) ≠ (vacuum q₁ q₂ b true).g (t,x) :=
  metric_ne_both q₁ q₂ b b hs x x ht.ne' (by rwa [abs_of_pos ht])

#print axioms probe_scale
#print axioms probe_shear
#print axioms spatial_gap
#print axioms metric_ne
#print axioms coincident_times
end ADM.Slice.Multi
