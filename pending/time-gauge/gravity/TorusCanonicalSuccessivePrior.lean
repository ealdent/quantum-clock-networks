import TorusCanonicalSuccessivePriorBase
/-! # Joint bin statistics under a prior, with no independence assumption -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Successive
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1600000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}

open MeasureTheory
open scoped Classical
attribute [local instance] reading_open
variable {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {μ : Measure (Reading a × Reading a)} [IsFiniteMeasure μ] {B : Set (ℝ × ℝ)}

/-- The inputs into this average are actual outcome probabilities.
Restricting the prior to the ordered triangle gives forward experiments. -/
def pooled (R : Protocol P L Y) (N : ℝ → ℕ) (q : Profile σ) (d : Slot)
    (y : X) (β : ScaleTT.Frame) (l v : ℝ) (x : Fock.Space)
    (μ : Measure (Reading a × Reading a)) (B : Set (ℝ × ℝ)) (S : Set (Fin 2 × Fin 2))
    (h : ℝ) :=
  ∫ z, sample R (N h) q d y h β z.1 z.2 l v x B S ∂μ

theorem Ready.prior (H : Ready R N q d y C K)
    (hm : Pair.Matched s β) (hx : x ∈ K) (hx₁ : ‖x‖ = 1) (hl : |l| ≤ C) (hv : |v| ≤ C)
    (hb : MeasurableSet B) (hf : ∀ᵐ z ∂μ, (z.1.val,z.2.val) ∉ frontier B)
    (S : Set (Fin 2 × Fin 2)) :
    Tendsto (pooled R N q d y β l v x μ B S) (𝓝[>] 0)
      (𝓝 (∫ z in footprint B, flags q d y s c z.1 z.2 l v x S ∂μ)) := by
  rw [← integral_indicator (footprint_meas hb)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    ?_ ?_ (integrable_const 1) ?_
  · exact Eventually.of_forall fun h =>
      (sample_continuous R (N h) q d y h β l v x B S).aestronglyMeasurable
  · refine Eventually.of_forall fun h => ae_of_all _ fun z => ?_
    have hi := sample_unit R (N h) q d y h β z.1 z.2 l v hx₁ B S
    rw [Real.norm_eq_abs,abs_of_nonneg hi.1]
    exact hi.2
  filter_upwards [hf] with z hz
  exact H.sample_limit hm hx hx₁ hl hv S hz

theorem Ready.mass (H : Ready R N q d y C K)
    (hm : Pair.Matched s β) (hx : x ∈ K) (hx₁ : ‖x‖ = 1) (hl : |l| ≤ C) (hv : |v| ≤ C)
    (hb : MeasurableSet B) (hf : ∀ᵐ z ∂μ, (z.1.val,z.2.val) ∉ frontier B) :
    Tendsto (pooled R N q d y β l v x μ B univ) (𝓝[>] 0) (𝓝 (μ.real (footprint B))) := by
  have h₀ := H.prior hm hx hx₁ hl hv hb hf univ
  simp only [flags_all,hx₁,one_pow,setIntegral_const,smul_eq_mul,mul_one] at h₀
  exact h₀

/-- Either or both *reported* scales may be selected. The prior can be smooth,
correlated or singular. Null boundary and positive limiting mass suffice. -/
theorem Ready.conditional (H : Ready R N q d y C K)
    (hm : Pair.Matched s β) (hx : x ∈ K) (hx₁ : ‖x‖ = 1) (hl : |l| ≤ C) (hv : |v| ≤ C)
    (hb : MeasurableSet B) (hf : ∀ᵐ z ∂μ, (z.1.val,z.2.val) ∉ frontier B)
    (hp : 0 < μ.real (footprint B)) (S : Set (Fin 2 × Fin 2)) :
    (∀ᶠ h : ℝ in 𝓝[>] 0, 0 < pooled R N q d y β l v x μ B univ h) ∧
    Tendsto (fun h => pooled R N q d y β l v x μ B S h /
      pooled R N q d y β l v x μ B univ h) (𝓝[>] 0)
      (𝓝 ((∫ z in footprint B, flags q d y s c z.1 z.2 l v x S ∂μ) /
        μ.real (footprint B))) := by
  have hd := H.mass hm hx hx₁ hl hv hb hf
  exact ⟨hd.eventually (lt_mem_nhds hp),(H.prior hm hx hx₁ hl hv hb hf S).div hd hp.ne'⟩

#print axioms Ready.prior
#print axioms Ready.mass
#print axioms Ready.conditional

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
