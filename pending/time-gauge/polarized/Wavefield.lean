import Outwards

/- **The mean geometry obeys the equation of waves on a cylinder.** The mean values on the axis are smooth functions of time in every state. From there the mean geometry at the other events is found by the average of `Rim`, and it obeys the equation of waves, exactly and behind every haze. -/
namespace Wavefield
open Swaps Mirror Weave Entries Relations Conjugate Shift Halfplane Glide Evolve Faithful Metric Pulse Meek Blur Lone Cuts Haze Grain Grasp Averages Torn Rim Veil Observe Events Drum Outwards
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Real

/-- The complex instants close to the real ones. -/
def close (δ : ℝ) : Set ℂ := {ζ | |ζ.im| < δ}

theorem close_open (δ : ℝ) : IsOpen (close δ) := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

theorem real_close {δ : ℝ} (d0 : 0 < δ) (t : ℝ) : (t : ℂ) ∈ close δ := by
  show |(t : ℂ).im| < δ
  rwa [Complex.ofReal_im, abs_zero]

/-- The real part of such a function has two continuous derivatives. -/
theorem tuned {S : ℂ → ℂ} {δ : ℝ} (d0 : 0 < δ) (h : DifferentiableOn ℂ S (close δ)) : ∃ h₁ h₂ : ℝ → ℝ, (∀ t, HasDerivAt (fun t : ℝ => (S t).re) (h₁ t) t) ∧ (∀ t, HasDerivAt h₁ (h₂ t) t) ∧ Continuous h₁ ∧ Continuous h₂ := by
  have step : ∀ {S : ℂ → ℂ}, DifferentiableOn ℂ S (close δ) → DifferentiableOn ℂ (deriv S) (close δ) ∧ ∀ t : ℝ, HasDerivAt (fun t : ℝ => (S t).re) (deriv S t).re t := fun {S} h =>
    ⟨h.deriv (close_open δ), fun t => ((h.differentiableAt ((close_open δ).mem_nhds (real_close d0 t))).hasDerivAt).real_of_complex⟩
  obtain ⟨h1, d1⟩ := step h
  obtain ⟨h2, d2⟩ := step h1
  refine ⟨fun t => (deriv S t).re, fun t => (deriv (deriv S) t).re, d1, d2, ?_, ?_⟩
  · exact Complex.continuous_re.comp (h1.continuousOn.comp_continuous Complex.continuous_ofReal (real_close d0))
  · exact Complex.continuous_re.comp (h2.continuousOn.comp_continuous Complex.continuous_ofReal (real_close d0))

/-- **The metric on the axis is a smooth function of time** in every state. -/
theorem metric_smooth (a b : Bool) (u : Deep (1 / 2)) : ∃ δ : ℝ, 0 < δ ∧ ∃ S : ℂ → ℂ, DifferentiableOn ℂ S (close δ) ∧ (∃ C, ∀ ζ ∈ close δ, ‖S ζ‖ ≤ C) ∧ ∀ t : ℝ, S t = metric t a b u u := by
  obtain ⟨k, hk, q, hq⟩ := u.2
  obtain ⟨s, hs⟩ := state_surjective q
  have hk' : k.bar.1.re = k.1.re := Complex.conj_re _
  let V : Set ℂ := close (k.1.re - 1 / 2)
  have one : ∀ c, Calm V (shared a b c k k s s) := fun c => by
    have l := (Tied.const (V := V) (bar facing s)).wipe (y := fun ζ => -(ζ * Complex.I) + k.bar.1) (by fun_prop) (fun ζ h => by
      have := (abs_lt.mp (show |ζ.im| < _ from h)).1
      have e : (-(ζ * Complex.I) + k.bar.1).re = ζ.im + k.1.re := by rw [Complex.add_re, hk']; simp
      rw [e]
      linarith) a c
    have r := (Tied.const (V := V) s).wipe (y := fun ζ => ζ * Complex.I + k.1) (by fun_prop) (fun ζ h => by
      have := (abs_lt.mp (show |ζ.im| < _ from h)).2
      have e : (ζ * Complex.I + k.1).re = -ζ.im + k.1.re := by simp
      rw [e]
      linarith) b c
    exact l.pair (r.map (shift ⟨k.1 + k.bar.1, by rw [Complex.add_re]; linarith [k.2, k.bar.2]⟩)) meet
  obtain ⟨d, C, hC⟩ := (one true).add (one false)
  refine ⟨k.1.re - 1 / 2, by linarith, fun ζ => shared a b true k k s s ζ + shared a b false k k s s ζ, d, ⟨C, hC⟩, fun t => ?_⟩
  have e : slide k (state s : State) = u.1 := by rw [hs]; exact hq
  show shared a b true k k s s t + shared a b false k k s s t = _
  rw [shared_real a b true hk hk s s e e, shared_real a b false hk hk s s e e, metric, Fintype.sum_bool]

variable {ε ρ : ℝ}

/-- The same behind a haze. -/
theorem haze_smooth (e0 : 0 < ε) (a b : Bool) (u : Deep (1 / 2)) : ∃ δ : ℝ, 0 < δ ∧ ∃ S : ℂ → ℂ, DifferentiableOn ℂ S (close δ) ∧ ∀ t : ℝ, S t = blend (haze ε t) a b u u := by
  obtain ⟨δ, d0, S, hS, ⟨C, hC⟩, real⟩ := metric_smooth a b u
  have im : ∀ (w : ℝ) (z : ℂ), ((w : ℂ) + z).im = z.im := fun w z => by simp
  refine ⟨δ, d0, fun ζ => ∫ w : ℝ, (haze ε 0 w : ℂ) * S (w + ζ), fun ζ hζ => ?_, fun t => ?_⟩
  · have hζ' : |ζ.im| < δ := hζ
    have near : ∀ z ∈ Metric.ball ζ (δ - |ζ.im|), z ∈ close δ := fun z hz => by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h1 := (Complex.abs_im_le_norm (z - ζ)).trans_lt hz
      rw [Complex.sub_im] at h1
      show |z.im| < δ
      calc |z.im| = |(z.im - ζ.im) + ζ.im| := by rw [sub_add_cancel]
        _ ≤ |z.im - ζ.im| + |ζ.im| := abs_add_le _ _
        _ < δ := by linarith
    have mem : ∀ z ∈ close δ, ∀ w : ℝ, (w : ℂ) + z ∈ close δ := fun z hz w => by
      show |((w : ℂ) + z).im| < δ
      rw [im]
      exact hz
    refine (Ends.holo (r := δ - |ζ.im|) (by linarith) (bound := fun w => haze ε 0 w * C) ((haze_integrable e0 0).mul_const _) (fun z hz => ?_) (Eventually.of_forall fun w z hz => ?_) (Eventually.of_forall fun w z hz => ?_)).differentiableWithinAt
    · exact ((Complex.continuous_ofReal.comp (haze_continuous e0 0)).mul (hS.continuousOn.comp_continuous (by fun_prop) (mem z (near z hz)))).aestronglyMeasurable
    · have d := (hS.differentiableAt ((close_open δ).mem_nhds (mem z (near z hz) w))).comp z (differentiableAt_id.const_add (w : ℂ))
      exact (d.const_mul _).differentiableWithinAt
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (haze_pos e0 _ _).le]
      exact mul_le_mul_of_nonneg_left (hC _ (mem z (near z hz) w)) (haze_pos e0 _ _).le
  · rw [blend, ← integral_add_right_eq_self (fun w : ℝ => (haze ε t w : ℂ) * metric w a b u u) t]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    show (haze ε 0 w : ℂ) * S (w + t) = (haze ε t (w + t) : ℂ) * metric (w + t) a b u u
    have h : haze ε t (w + t) = haze ε 0 w := by simp only [haze, add_sub_cancel_right, sub_zero]
    rw [show (w : ℂ) + t = ((w + t : ℝ) : ℂ) by push_cast; rfl, real, h]

/-- The mean geometry at an event, in the state `u`. -/
noncomputable def field (ε : ℝ) (a b : Bool) (u : Deep (1 / 2)) (ρ τ : ℝ) : ℝ := (blend (event ε ρ τ) a b u u).re

/-- The mean geometry on the axis, behind the same haze. -/
noncomputable def core (ε : ℝ) (a b : Bool) (u : Deep (1 / 2)) (τ : ℝ) : ℝ := (blend (haze ε τ) a b u u).re

theorem blend_real (f : ℝ → ℝ) (a b : Bool) (u : Deep (1 / 2)) : blend f a b u u = ((blend f a b u u).re : ℂ) := by
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  rw [blend_conj]
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only [metric_symm w b a])

theorem core_smooth (e0 : 0 < ε) (a b : Bool) (u : Deep (1 / 2)) : ∃ h₁ h₂ : ℝ → ℝ, (∀ t, HasDerivAt (core ε a b u) (h₁ t) t) ∧ (∀ t, HasDerivAt h₁ (h₂ t) t) ∧ Continuous h₁ ∧ Continuous h₂ := by
  obtain ⟨δ, d0, S, hS, real⟩ := haze_smooth e0 a b u
  obtain ⟨h₁, h₂, d1, d2, c1, c2⟩ := tuned d0 hS
  simp only [real] at d1
  exact ⟨h₁, h₂, d1, d2, c1, c2⟩

/-- **The geometry on the axis gives the geometry everywhere**: the mean geometry at the distance `ρ` is the average of the one on the axis over the times `τ - ρ cos θ`. -/
theorem field_ring (e0 : 0 < ε) (r0 : 0 < ρ) (a b : Bool) (u : Deep (1 / 2)) (τ : ℝ) : field ε a b u ρ τ = ring (core ε a b u) ρ τ := by
  obtain ⟨h₁, h₂, d1, -, -, -⟩ := core_smooth e0 a b u
  have c : Continuous (core ε a b u) := continuous_iff_continuousAt.mpr fun t => (d1 t).continuousAt
  obtain ⟨mc, C, hC⟩ := metric_tame a b u u
  have s := veil_swap (rim_integrable r0 τ) e0 mc hC
  have t : ∀ c, (rim ρ τ c : ℂ) * ∫ w, (haze ε c w : ℂ) * metric w a b u u = ((rim ρ τ c * core ε a b u c : ℝ) : ℂ) := fun c => by
    show (rim ρ τ c : ℂ) * blend (haze ε c) a b u u = _
    rw [blend_real]
    push_cast
    rfl
  simp only [t] at s
  rw [show ∫ c, ((rim ρ τ c * core ε a b u c : ℝ) : ℂ) = ((∫ c, rim ρ τ c * core ε a b u c : ℝ) : ℂ) from integral_ofReal, rim_average r0 τ c] at s
  exact congrArg Complex.re s

/-- **The mean geometry at the events obeys the equation of waves on a cylinder**, in every state and behind every haze. At the axis it goes over into the geometry there. -/
theorem field_waves (e0 : 0 < ε) (a b : Bool) (u : Deep (1 / 2)) : ∃ Fτ Fττ Fρ Fρρ : ℝ → ℝ → ℝ, (∀ ρ > 0, ∀ τ, HasDerivAt (fun τ => field ε a b u ρ τ) (Fτ ρ τ) τ ∧ HasDerivAt (fun τ => Fτ ρ τ) (Fττ ρ τ) τ
      ∧ HasDerivAt (fun ρ => field ε a b u ρ τ) (Fρ ρ τ) ρ ∧ HasDerivAt (fun ρ => Fρ ρ τ) (Fρρ ρ τ) ρ ∧ Fττ ρ τ = Fρρ ρ τ + Fρ ρ τ / ρ)
    ∧ ∀ τ, Tendsto (fun ρ => field ε a b u ρ τ) (𝓝[>] 0) (𝓝 (core ε a b u τ)) := by
  obtain ⟨h₁, h₂, d1, d2, c1, c2⟩ := core_smooth e0 a b u
  refine ⟨ring h₁, ring h₂, tilt h₁, bend h₂, fun ρ r0 τ => ⟨?_, ring_time d2 c2 ρ τ, ?_, tilt_out d2 c2 ρ τ, ?_⟩, fun τ => ?_⟩
  · simp only [field_ring e0 r0]
    exact ring_time d1 c1 ρ τ
  · refine (ring_out d1 c1 ρ τ).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds r0] with x hx
    exact field_ring e0 hx a b u τ
  · have := drum d2 c2 ρ τ
    field_simp
    linarith
  · have t := (ring_out d1 c1 0 τ).continuousAt.tendsto
    rw [ring_axis] at t
    refine (t.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (field_ring e0 hx a b u τ).symm

#print axioms close_open
#print axioms real_close
#print axioms tuned
#print axioms metric_smooth
#print axioms haze_smooth
#print axioms blend_real
#print axioms core_smooth
#print axioms field_ring
#print axioms field_waves
end Wavefield
