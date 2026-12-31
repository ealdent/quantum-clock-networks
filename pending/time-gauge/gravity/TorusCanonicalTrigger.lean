import TorusCanonicalTriggerWitness
/-! # Two gravitational interventions selected by the quantum display -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
open Filter Set Successive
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
set_option maxHeartbeats 1800000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g f : ℕ → Reading a}

variable {radius : ℝ}

/-- One installation, two tests. The second port registers the first probe
even after discarding its recorded port. With another choice of thresholds
on that installation, the two actual ports have a nonproduct table.
The sampling period, cutoff, thresholds, and intervention strengths in
each test are independent of the unknown phase. -/
theorem triggered (P : Apparatus ρ w D) (L : ArrayClock p b s c a) (d : Slot)
    (ha : 0 < a) (hc : c ≠ 0) (hr : 0 < radius) (hK : IsCompact K) :
    ∃ F : Plan P L d K radius (a/10), ∃ r t : Reading a,
    (r.val,t.val) ∈ F.bins ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
    (∀ x ∈ K, ‖x‖ = 1 → ∀ θ φ : ℝ, Phase a θ → Phase a φ →
      portEvent F ha h β θ F.r F.t F.l F.v x bright + 1/8 <
        portEvent F ha h β φ F.r F.t 0 F.v x bright) ∧
    (∀ θ : ℝ, Phase a θ →
      1/512 < minor (fun i j => portEvent F ha h β θ r t F.v F.v F.z {(i,j)})) := by
  obtain ⟨F⟩ := one_plan P L d ha hc hr (by positivity : 0 < a/10) hK
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := F.order
  obtain ⟨u,hu,hu'⟩ := exists_between h₂
  obtain ⟨v,hv,hv'⟩ := exists_between h₄
  have hshort := F.short
  let r : Reading a := ⟨u,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  let t : Reading a := ⟨v,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have hrt : (r.val,t.val) ∈ F.bins := ⟨⟨hu,hu'⟩,⟨hv,hv'⟩⟩
  refine ⟨F,r,t,hrt,?_⟩
  filter_upwards [disturbance F ha (by linarith) hK,dependence F ha le_rfl hK hrt]
    with h hh hi β hm
  exact ⟨hh β hm,hi β hm⟩

#print axioms triggered

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
