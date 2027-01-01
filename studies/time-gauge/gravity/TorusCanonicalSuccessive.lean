import TorusCanonicalSuccessiveDependence
import TorusCanonicalSuccessiveSupport
/-! # Two successive clock tapes and a measured gravitational disturbance -/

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
variable {radius τ : ℝ}

/-- All choices are fixed before the prior. -/
structure Plan (P : Apparatus ρ w D) (L : ArrayClock p b s c a) (d : Slot)
    (K : Set Fock.Space) (radius τ : ℝ) where
  y : X
  inside : ‖y‖ < radius
  σ : ℝ
  pos : 0 < σ
  q : Profile σ
  r : Reading a
  t : Reading a
  short : t.val < τ
  l : ℝ
  v : ℝ
  z : Fock.Space
  trial : Setting L q d y r t l v K z
  Y : Set Fock.Space
  compact : IsCompact Y
  N : ℝ → ℕ
  protocol : Protocol P L Y
  ready : Ready protocol N q d y (max |l| |v|) (insert z K)
  r₀ : ℝ
  r₁ : ℝ
  t₀ : ℝ
  t₁ : ℝ
  order : 0 < r₀ ∧ r₀ < r₁ ∧ r₁ < t₀ ∧ t₀ < t₁ ∧ t₁ < t.val
  open_test : ∀ r' t' : Reading a, r'.val ∈ Ioo r₀ r₁ → t'.val ∈ Ioo t₀ t₁ →
    Linked (law q d y s c r' t' v v z)

theorem one_plan (P : Apparatus ρ w D) (L : ArrayClock p b s c a) (d : Slot)
    (ha : 0 < a) (hc : c ≠ 0) (hr : 0 < radius) (ht : 0 < τ) (hK : IsCompact K) :
    Nonempty (Plan P L d K radius τ) := by
  obtain ⟨y,σ,hσ,q,r,t,l,v,z,hy,hτ,H⟩ := setting L d ha hc hr ht hK
  obtain ⟨Y,N,R,hY,hR⟩ := schedule P L q d H.silent hc (max |l| |v|) (hK.insert z)
  obtain ⟨a₀,a₁,b₀,b₁,h₀,h₁,h₂,h₃,h₄,h₅⟩ := H.windows
  exact ⟨⟨y,hy,σ,hσ,q,r,t,hτ,l,v,z,H,Y,hY,N,R,hR,a₀,a₁,b₀,b₁,
    ⟨h₀,h₁,h₂,h₃,h₄⟩,h₅⟩⟩

namespace Plan
variable (F : Plan P L d K radius τ)

def bins := Ioo F.r₀ F.r₁ ×ˢ Ioo F.t₀ F.t₁

/-- Both experiments still print the first clock tape. -/
theorem disturbance :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 →
      sample F.protocol (F.N h) F.q d F.y h β F.r F.t F.l F.v x univ bright + 1/8 <
        sample F.protocol (F.N h) F.q d F.y h β F.r F.t 0 F.v x univ bright := by
  let C := max |F.l| |F.v|
  have ho : Reaches F.q d F.y s c a C K F.Y :=
    ⟨fun _ hx => F.ready.reach.1 (mem_insert_of_mem _ hx),
      fun x hx => F.ready.reach.2 x (mem_insert_of_mem _ hx)⟩
  have hs : Ready F.protocol F.N F.q d F.y C K :=
    ⟨F.ready.grow,ho,F.ready.tracking⟩
  exact hs.impact (le_max_left ..) (le_max_right ..) F.trial.shift

/-- At unequal ordered times the measured table has a positive minor. -/
theorem linked :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ r t : Reading a, (r.val,t.val) ∈ F.bins →
      1/512 < minor (fun i j =>
        sample F.protocol (F.N h) F.q d F.y h β r t F.v F.v F.z univ {(i,j)}) := by
  filter_upwards [F.ready.minor_bound] with h hh β hm r t hrt
  exact hh β hm F.z (mem_insert ..) F.trial.norm r t F.v F.v
    (le_max_right ..) (le_max_right ..) (F.open_test r t hrt.1 hrt.2)

/-- The separation survives conditioning on the two displayed bins. -/
theorem displayed {β : ScaleTT.Frame} (hm : Pair.Matched s β)
    {μ : Measure (Reading a × Reading a)} [IsFiniteMeasure μ]
    (hf : ∀ᵐ z ∂μ, (z.1.val,z.2.val) ∉ frontier F.bins)
    (hp : 0 < μ.real (footprint F.bins)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      0 < pooled F.protocol F.N F.q d F.y β F.v F.v F.z μ F.bins univ h ∧
      1/512 < minor (observed F.protocol F.N F.q d F.y β F.v F.v F.z μ F.bins h) :=
  F.ready.prior_minor hm (mem_insert ..) F.trial.norm (le_max_right ..) (le_max_right ..)
    (measurableSet_Ioo.prod measurableSet_Ioo) hf hp (fun r t hrt => F.open_test r t hrt.1 hrt.2)

end Plan

#print axioms one_plan
#print axioms Plan.disturbance
#print axioms Plan.linked
#print axioms Plan.displayed

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
