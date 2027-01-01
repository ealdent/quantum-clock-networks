import SliceLaunchGap

/-! # Distinct marked kicks have distinct initial shear velocities -/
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

open TorusAtlas (shearUnit)
open TorusAtlas.Homogeneous (signal)
open TorusModuli (matrix)
open Multi (spatialProbe)

private theorem kick_eq {N₁ N₂ : ℝ} (hc : c ≠ 0) (h₁ : rate s c p₁ ^ 2 * N₁ ^ 2 = 1)
    (h₂ : rate s c p₂ ^ 2 * N₂ ^ 2 = 1) (ho₁ : c * N₁ < 0) (ho₂ : c * N₂ < 0)
    (he : 2 * N₁ * exp (-(3*s)) * p₁ = 2 * N₂ * exp (-(3*s)) * p₂) :
    p₁ = p₂ := by
  have hv : N₁ * p₁ = N₂ * p₂ := by
    apply mul_left_cancel₀ (show 2 * exp (-(3*s)) ≠ 0 by positivity)
    linear_combination he
  have hn : N₁ ^ 2 = N₂ ^ 2 := by
    rw [rate_sq] at h₁ h₂
    apply mul_left_cancel₀ (pow_ne_zero 2 hc)
    have hv' := congrArg (fun x : ℝ => x ^ 2) hv
    dsimp only at hv'
    linear_combination 16*h₁ - 16*h₂ - (8/3)*exp (-(6*s))*hv'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hn with h | h
  · have hN : N₂ ≠ 0 := fun hz => by rw [hz,mul_zero] at ho₂; exact lt_irrefl 0 ho₂
    rw [h] at hv
    exact mul_left_cancel₀ hN hv
  · rw [h] at ho₁
    linarith only [ho₁,ho₂]

variable (q₁ : Launch u a j₁ p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j₂ p₂ T₂ ε₂ γ₂)
include q₁ q₂

theorem speed_ne (b : Gauge u) (hneq : j₁ ≠ j₂ ∨ p₁ ≠ p₂) :
    u.velocity (γ₁ 0) (shearUnit j₁) ≠ u.velocity (γ₂ 0) (shearUnit j₁) := by
  by_cases h : j₁ = j₂
  · intro he
    rw [speed q₁ b,speed q₂ b,if_pos h,if_pos rfl,mul_one,mul_one] at he
    exact (hneq.resolve_left (not_not.mpr h)) (kick_eq u.branch
      (lapse_square (q₁.clock.inside _ q₁.clock.start) q₁.clock.initial b 0)
      (lapse_square (q₂.clock.inside _ q₂.clock.start) q₂.clock.initial b 0)
      (b.oriented _ _) (b.oriented _ _) he)
  · rw [speed q₂ b,if_neg h,mul_zero]
    exact (velocity_pos q₁).ne'

/-- Every sufficiently small nonzero time works simultaneously for all observation points
and gauge witnesses. The two launches can differ in the slot, the signed kick, or both. -/
theorem all_gap (b : Gauge u) (hneq : j₁ ≠ j₂ ∨ p₁ ≠ p₂) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ (b₁ b₂ : Gauge u) (x y : X),
      (Einstein.segmentFrame b₁ (Signal.segment q₁)).g (t,x) ≠
        (Einstein.segmentFrame b₂ (Signal.segment q₂)).g (t,y) := by
  have hd := (q₁.clock.signal_deriv j₁ q₁.clock.start).sub
    (q₂.clock.signal_deriv j₁ q₂.clock.start)
  have hm := hd.tendsto_slope_zero.eventually (eventually_ne_nhds (sub_ne_zero.mpr
    (speed_ne q₁ q₂ b hneq)))
  have ht : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < min T₁ T₂ :=
    continuousAt_id.abs.eventually (gt_mem_nhds (by
      simpa using lt_min q₁.duration q₂.duration))
  filter_upwards [hm,ht.filter_mono nhdsWithin_le_nhds] with t hs h
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h.le
  intro b₁ b₂ x y he
  have hh := congrArg (spatialProbe (matrix (Pi.single j₁ 1))) he
  rw [spatial_signal q₁ b₁ x h₁,spatial_signal q₂ b₂ y h₂] at hh
  have he' := mul_left_cancel₀ (Real.exp_pos _).ne' hh
  exact hs (by simp only [Pi.sub_apply,zero_add,initial_signal q₁,initial_signal q₂,
    he',sub_self,smul_zero])

#print axioms speed_ne
#print axioms all_gap

end ADM.Slice.LaunchRate
