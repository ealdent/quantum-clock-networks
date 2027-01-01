import TorusGravitonSurveyQuietSpectral

/-! # Spectral events at fixed positive resolution -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusAtlas.Clip.Boundary (particles)
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels)
open Sample (Hilbert)
open Edge (travel travel_unit)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a x t h M ε η δ : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {B : Set Hilbert}
  {y z : Hilbert} {f : Labels → ℝ}

namespace Spectral
variable {K : AntiWick.Infinite.End}
/-- A fixed positive resolution at the limiting value. The event can
be otherwise arbitrary, even depending on h. -/
def Buffered (r δ : ℝ) (E : Set ℝ) : Prop :=
  ∀ x : ℝ, |x-r| < δ → (x ∈ E ↔ r ∈ E)

/-- The exact probability of the sharp spectral event E. -/
def probability (hk : IsSelfAdjoint K) (y : Hilbert) (E : Set ℝ) :=
  (law hk y).real ((fun p : spectrum ℝ K => (p:ℝ)) ⁻¹' E)

theorem outside (hk : IsSelfAdjoint K) (y : Hilbert) (r : ℝ)
    (hδ : 0 < δ) {E : Set ℝ} (hs : ∀ x ∈ E, δ ≤ |x-r|) :
    δ^2 * probability hk y E ≤ ‖K y - (r:ℂ) • y‖^2 :=
  tail hk y r hδ (fun p hp => hs p hp)

theorem buffered_error (hk : IsSelfAdjoint K) (hy : ‖y‖ = 1) (r : ℝ)
    (hδ : 0 < δ) {E : Set ℝ} (hE : MeasurableSet E) (hb : Buffered r δ E) :
    δ^2 * |probability hk y E - E.indicator (fun _ => (1:ℝ)) r| ≤
      ‖K y - (r:ℂ) • y‖^2 := by
  by_cases hr : r ∈ E
  · have he : probability hk y Eᶜ = 1 - probability hk y E := by
      unfold probability
      rw [preimage_compl,measureReal_compl (hE.preimage measurable_subtype_coe),mass,hy,one_pow]
    rw [Set.indicator_of_mem hr,abs_sub_comm,← he,abs_of_nonneg (show 0 ≤ probability hk y Eᶜ
      from measureReal_nonneg)]
    exact outside hk y r hδ fun x hx => le_of_not_gt fun h => hx ((hb x h).mpr hr)
  rw [Set.indicator_of_notMem hr,sub_zero,abs_of_nonneg (show 0 ≤ probability hk y E
    from measureReal_nonneg)]
  exact outside hk y r hδ fun x hx => le_of_not_gt fun h => hr ((hb x h).mp hx)

theorem selfAdjoint (P : Detector) (h : ℝ) : IsSelfAdjoint (P.dilate (Real.sqrt h)).act :=
  physical_selfAdjoint _ _ _ (P.dilate (Real.sqrt h)).invariant

/-- The spectral probabilities of a single detector are uniformly insensitive
to launch, readout and input for every event with a fixed buffer at its limit. -/
theorem uniform (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1)
    (P : Detector) (hp : ContinuousAt P.value 0) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
      ∀ E : Set ℝ, MeasurableSet E → Buffered (P.value 0) δ E →
        |probability (selfAdjoint P h) (travel β ρ w h x y t) E -
          E.indicator (fun _ => (1:ℝ)) (P.value 0)| < ε := by
  filter_upwards [strong_uniform w ρ hB hu P hp
    (show 0 < δ * Real.sqrt ε by positivity)] with h hh y hy β hm x t hx ht E hE he
  have hb := buffered_error (selfAdjoint P h) (travel_unit β ρ w h x t (hu y hy))
    (P.value 0) hδ hE he
  have hs := pow_lt_pow_left₀ (hh y hy β hm x t hx ht) (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow,Real.sq_sqrt hε.le] at hs
  exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos hδ)).mp (hb.trans_lt hs)

/-- Any comparison using the same positive-resolution binning has
vanishing event probability gap, uniformly over all unions of its bins. -/
theorem no_contrast (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1)
    (P : Detector) (hp : ContinuousAt P.value 0) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B, ∀ z ∈ B, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t x' t' : ℝ, |x| ≤ a → |t| ≤ a → |x'| ≤ a → |t'| ≤ a →
      ∀ E : Set ℝ, MeasurableSet E → Buffered (P.value 0) δ E →
        |probability (selfAdjoint P h) (travel β ρ w h x y t) E -
         probability (selfAdjoint P h) (travel β ρ w h x' z t') E| < ε := by
  filter_upwards [uniform w ρ hB hu P hp hδ (half_pos hε)]
    with h hh y hy z hz β hm x t x' t' hx ht hx' ht' E hE he
  have h₁ := hh y hy β hm x t hx ht E hE he
  have h₂ := hh z hz β hm x' t' hx' ht' E hE he
  rw [abs_lt] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

open scoped ContinuousFunctionalCalculus in
/-- A quantitative spectral bound also covering soft readout bins, including
ones whose transition region crosses the limiting value. -/
theorem response_bound (hk : IsSelfAdjoint K) (hy : ‖y‖ = 1) (r : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) (hM : 0 ≤ M)
    (ht : ∀ x, |g x - g r| ≤ M * |x-r|) :
    |(∫ p, g (p:ℝ) ∂law hk y) - g r| ≤ M * ‖K y - (r:ℂ) • y‖ := by
  letI : CStarAlgebra AntiWick.Infinite.End := {}
  have hi (f : spectrum ℝ K → ℝ) (hf : Continuous f) : Integrable f (law hk y) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc (b : ℝ) : (∫ _p, b ∂law hk y) = b := by
    rw [integral_const,mass,hy,one_pow,one_smul]
  let m := ∫ p, |(p:ℝ)-r| ∂law hk y
  have hm : m ≤ ‖K y - (r:ℂ) • y‖ := by
    have hj : (∫ p, 2*m*|(p:ℝ)-r| ∂law hk y) ≤
        ∫ p, ((p:ℝ)-r)^2 + m^2 ∂law hk y := by
      refine integral_mono (hi _ (by fun_prop)) (hi _ (by fun_prop)) ?_
      intro p
      dsimp only
      nlinarith only [sq_nonneg (|(p:ℝ)-r|-m),sq_abs ((p:ℝ)-r)]
    rw [integral_const_mul,integral_add (hi _ (by fun_prop)) (integrable_const _),
        hc,centered] at hj
    change 2*m*m ≤ _ at hj
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [hj]
  have he := integral_sub (hi (fun p => g p) (by fun_prop)) (integrable_const (g r))
  rw [hc] at he
  rw [← he]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (hi _ (by fun_prop))
      (hi (fun p => M * |(p:ℝ)-r|) (by fun_prop)) (fun p => ht p)).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hm hM

/-- The same bound holds uniformly for all soft event responses with
a common positive-resolution slope bound about the limiting value. -/
theorem responses (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1)
    (P : Detector) (hp : ContinuousAt P.value 0) (hM : 0 < M) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
      ∀ g : ℝ → ℝ, Continuous g → (∀ z, |g z - g (P.value 0)| ≤ M * |z-P.value 0|) →
        |(∫ p, g (p:ℝ) ∂law (selfAdjoint P h) (travel β ρ w h x y t)) - g (P.value 0)| < ε := by
  filter_upwards [strong_uniform w ρ hB hu P hp (div_pos hε hM)]
    with h hh y hy β hm x t hx ht g hg hL
  exact (response_bound _ (travel_unit β ρ w h x t (hu y hy)) _ hg hM.le hL).trans_lt
    ((lt_div_iff₀' hM).mp (hh y hy β hm x t hx ht))

#print axioms response_bound
#print axioms responses
#print axioms buffered_error
#print axioms uniform
#print axioms no_contrast
end Spectral

/-- The same h and state satisfy the survey accuracy guarantee and
the classical quiet limit. -/
theorem Apparatus.quiet_accurate {K : Set Edge.Parameters} (A : Apparatus K)
    (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1)
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ M) (hp : ContinuousAt f 0)
    (hη : 0 < η) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B, A.Accurate w ρ h ε δ y ∧
      ∀ β : ScaleTT.Frame, Matched s β → ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
        |Packet.husimi (travel β ρ w h x y t) h f - f 0| < η := by
  filter_upwards [A.uniform w ρ hB hu he hd, quiet_uniform w ρ hB hu hf hb hp hη]
    with h hc hq y hy
  exact ⟨hc y hy,hq y hy⟩

#print axioms Apparatus.quiet_accurate

end ADM.Quantum.Osgood.Pair.Survey
