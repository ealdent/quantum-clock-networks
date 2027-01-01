import TorusCanonicalAutonomousAccuracy
/-! # Uniform accuracy for any unknown coherent entry phase -/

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
set_option maxHeartbeats 850000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}


/-- One scale threshold h₀ works for every finite phase register,
its exact amplitudes and its phase offsets, even as their number grows.
The record has a fixed readout ignoring the entry phase. -/
theorem uniform_reading (H : Ready R N q d y C K) (hK : IsCompact K) (ha : 0 < a)
    (he : 0 < ε) (h₀ : 0 ≤ r.val) (hr : r.val ≤ a/10)
    (ht : t.val ≤ a/3) (hd : r.val < t.val) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 2 ≤ ticks R h ∧ 4 * spacing a (ticks R h) < ε ∧
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x ∈ K, ‖x‖ = 1 →
      ∀ l v : ℝ, |l| ≤ C → |v| ≤ C →
      ∀ (φ : Type) [Fintype φ] (θ : φ → ℝ) (z : φ → ℂ), (∀ i, Phase a (θ i)) →
      ∑ i, ‖z i‖^2 = 1 → Reliable R (N h) q d y h β r t l v (ticks R h) ha θ z x ε := by
  filter_upwards [on_mesh H hK ha (by positivity : 0 < ε/5) h₀ hr ht hd,
      busy_small R (by positivity : 0 < ε/5),
      (spacing_small R).eventually (gt_mem_nhds (by positivity : 0 < ε/4))]
    with h hh hb hδ
  refine ⟨hh.1,by linarith,?_⟩
  intro β hm x hx hn l v hl hv φ _ θ z hθ hz
  exact reliable_of_accurate R (N h) q d y h β r t l v (ticks R h) ha θ z x hz hn hθ hh.1 he hb
    fun i => (hh.2 _ (hθ i)).2 β hm x hx hn l v hl hv

#print axioms uniform_reading

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
