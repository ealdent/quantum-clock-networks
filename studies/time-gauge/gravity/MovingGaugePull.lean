import MovingGaugeDecode
import MovingGaugeForm

/-! # From a measurable angular profile to the observed commutation law -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Slice.Pair
variable {X Ω : Type} [MeasurableSpace X] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [BorelSpace X] [FiniteDimensional ℝ X] {ν ρ : Measure X} [ν.IsAddHaarMeasure]
    [IsProbabilityMeasure ρ] {C : X → ℝ} {c : ℝ}
    [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Op (Lp ℂ 2 μ)} {θ : Ω → ℝ} {τ : ℝ}
    {U : ℝ → Op (Lp ℂ 2 μ)} {R : ℝ → Ω → Ω} {a : ℝ → Ω → ℂ}

/-- Per realization, with no measurability requirement on the choice of J.
The observable is computed from Y alone. -/
structure Profile (ν : Measure X) (C : X → ℝ) (Y : ℕ → X → X → ℝ)
    (J : X → X →L[ℝ] X) : Prop where
  meas : ∀ n, Measurable (Function.uncurry (Y n))
  nonzero : ∀ x, (J x).det ≠ 0
  cont : ContinuousAt (fun x => |(J x).det| / (1+|(J x).det|)) 0
  sample : ∀ᵐ x ∂ν, ∀ᵐ v ∂ν,
    Tendsto (stat (fun n => Y n x v)) atTop (𝓝 (C (J x v)))

theorem Profile.eq {Y : ℕ → X → X → ℝ} {J : X → X →L[ℝ] X}
    (h : Profile ν C Y J) (hc : 0 < c) (hm : ν.real {v | C v < 1} = c) (hr : ρ ≪ ν) :
    decode ν ρ c Y = |(J 0).det| / (1+|(J 0).det|) :=
  decode_eq h.meas hc hm hr J h.nonzero h.cont h.sample

theorem Profile.strict {Y : ℕ → X → X → ℝ} {J : X → X →L[ℝ] X}
    (h : Profile ν C Y J) (hc : 0 < c) (hm : ν.real {v | C v < 1} = c) (hr : ρ ≪ ν) :
    0 < decode ν ρ c Y ∧ decode ν ρ c Y < 1 := by
  rw [h.eq hc hm hr]
  have hp := abs_pos.mpr (h.nonzero 0)
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- Any weighted composition implementation, including possible phases.
R is the inverse action. -/
theorem character_of_pull (ht : Reads T θ)
    (hu : ∀ t x, ⇑(U t x) =ᵐ[μ] fun z => a t z * x (R t z))
    (hk : ∀ t, Measure.QuasiMeasurePreserving (R t) μ μ)
    (hl : ∀ t, ∀ᵐ z ∂μ, θ (R t z) = θ z +
      (Real.exp (τ*t)-1)*θ z*(1-θ (R t z))) :
    Character U T τ := by
  intro t x
  apply Lp.ext
  filter_upwards [hu t (T x), (hk t).ae (ht x),hl t,
    Lp.coeFn_add (T (U t x)) ((Real.exp (τ*t)-1) • T (U t (x-T x))),
    ht (U t x),hu t x,Lp.coeFn_smul (Real.exp (τ*t)-1) (T (U t (x-T x))),
    ht (U t (x-T x)),hu t (x-T x),(hk t).ae (Lp.coeFn_sub x (T x))]
    with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  rw [h₁,h₄,Pi.add_apply,h₅,h₆,h₇,Pi.smul_apply,← Complex.coe_smul,
    smul_eq_mul,h₈,h₉,h₁₀,Pi.sub_apply,h₂]
  have hc := congrArg (fun r : ℝ => (r:ℂ)) h₃
  push_cast at hc
  nth_rw 1 [hc]
  push_cast
  ring

/-- The two profiles may be obtained on a single chart sample. The
choice of latent derivative fields need not descend to the observed
space, and the exceptional set may depend on t. -/
theorem character_of_profiles {Y : Ω → ℕ → X → X → ℝ}
    (ht : Reads T (fun z => decode ν ρ c (Y z)))
    (hu : ∀ t x, ⇑(U t x) =ᵐ[μ] fun z => a t z * x (R t z))
    (hk : ∀ t, Measure.QuasiMeasurePreserving (R t) μ μ)
    (hc : 0 < c) (hm : ν.real {v | C v < 1} = c) (hr : ρ ≪ ν)
    (hp : ∀ t, ∀ᵐ z ∂μ, ∃ J J' : X → X →L[ℝ] X, Profile ν C (Y (R t z)) J ∧
      Profile ν C (Y z) J' ∧ |(J' 0).det| = |(J 0).det| / Real.exp (τ*t)) :
    Character U T τ := by
  refine character_of_pull ht hu hk ?_
  intro t
  filter_upwards [hp t] with z hz
  obtain ⟨J,J',h,h',he⟩ := hz
  rw [h.eq hc hm hr,h'.eq hc hm hr,he]
  exact logistic (abs_pos.mpr (h.nonzero 0)) (Real.exp_pos _)

#print axioms Profile.strict
#print axioms character_of_pull
#print axioms character_of_profiles
end ADM.MovingGauge
