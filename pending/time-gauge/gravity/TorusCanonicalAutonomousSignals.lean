import TorusCanonicalAutonomousExperiment
/-! # One normalized state, one readout, and two independent tests -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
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
set_option maxHeartbeats 3100000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}


variable {radius : ℝ}

private theorem third_minor (p : Fin 2 → Fin 2 → ℝ) :
    minor (fun i j => (1:ℝ)/3*p i j) = 1/9*minor p := by unfold minor; ring

/-- One unconditioned table. Control zero probes the first port, control one
bypasses it on the same input, and control two probes joint dependence.
The factors one third and one ninth are retained in the bounds. -/
theorem autonomous (P : Apparatus ρ w D) (L : ArrayClock p b s c a) (d : Slot)
    (ha : 0 < a) (hc : c ≠ 0) (hr : 0 < radius) (hK : IsCompact K) :
    ∃ F : Plan P L d K radius (a/10), ∃ r t : Reading a,
    (r.val,t.val) ∈ F.bins ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
    ∀ x ∈ K, ‖x‖ = 1 →
    ∀ (φ : Type) [Fintype φ] (θ : φ → ℝ) (z : φ → ℂ), (∀ i, Phase a (θ i)) →
      ∑ i, ‖z i‖^2 = 1 → ∀ ψ : View,
      ‖jointState F ha h β r t θ z x ψ‖ = 1 ∧
      jointProb F ha h β r t θ z x ψ 0 bright + 1/24 <
        jointProb F ha h β r t θ z x ψ 1 bright ∧
      1/4608 < minor (fun i j => jointProb F ha h β r t θ z x ψ 2 {(i,j)}) := by
  obtain ⟨F⟩ := one_plan P L d ha hc hr (by positivity : 0 < a/10) hK
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := F.order
  obtain ⟨u,hu,hu'⟩ := exists_between h₂
  obtain ⟨v,hv,hv'⟩ := exists_between h₄
  have hshort := F.short
  let r : Reading a := ⟨u,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  let t : Reading a := ⟨v,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have hrt : (r.val,t.val) ∈ F.bins := ⟨⟨hu,hu'⟩,⟨hv,hv'⟩⟩
  refine ⟨F,r,t,hrt,?_⟩
  filter_upwards [measured_shift F ha (by linarith) hK,measured_minor F ha le_rfl hK hrt]
    with h hh hi β hm x hx hn φ _ θ z hθ hz ψ
  refine ⟨jointState_unit F ha h β r t θ z x ψ hz hn,?_,?_⟩
  · rw [jointProb_eq,jointProb_eq]
    have H := hh β hm x hx hn φ θ z hθ hz z hz ψ ψ
    change 1/3*reading F ha h β θ z ψ F.r F.t F.l F.v x bright + 1/24 <
      1/3*reading F ha h β θ z ψ F.r F.t 0 F.v x bright
    linarith only [H]
  · simp_rw [jointProb_eq]
    rw [third_minor]
    have H := hi β hm φ θ z hθ hz ψ
    change 1/4608 < 1/9*minor (fun i j => reading F ha h β θ z ψ r t F.v F.v F.z {(i,j)})
    linarith only [H]

#print axioms autonomous

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
