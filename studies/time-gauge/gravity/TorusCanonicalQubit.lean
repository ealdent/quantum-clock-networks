import TorusCanonicalModeLaw

/-! # A vacuum gravitational clock reads an unknown gravitational qubit -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open scoped Real Topology InnerProductSpace ComplexConjugate
open ADM.Slice (X)
open ADM.Slice.WaveSharp (Momentum angle phase phase_norm phase_neg phase_add)
open ADM.Slice.Tidal
open Smear (Profile)
open Scalar (omega)
open Fock (ground embed)
open Fock.Pulse (U U_norm U_zero U_deriv localUnitary localUnitary_shift)
open Apparatus (mean mean_eq)
open Measurement (epoch)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1300000
variable {δ δ' s c a radius ν : ℝ} {p : Profile δ} {b : Slot}

variable {q : Profile δ'} {d : Slot}
variable (F : Line q d ν)

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {J : Reserve E} {D : Layout J} {u₀ : Atlas s c}
  {w : Window u₀ a} {ρ : TorusQuantum.Width} {P : Apparatus ρ w D}
  {β : ScaleTT.Frame} {L : ArrayClock p b s c a}
  {G : Geometry L.scan q radius} (R : Protocol P L (family G.line))


open AntiWick.Infinite (AllMode AllOcc neutral End)
open TorusAtlas.Clip.Boundary (particles particles_dense)
open Pair.Sample (ev IsPOVM)
open scoped Classical
/-- Fix the devices, the encoding of both basis vectors and the entire
    parameter schedule before specifying the qubit or the reading. -/
theorem gravitational_qubit (s : ℝ) (hc : c ≠ 0) (ρ : TorusQuantum.Width)
    (p : Profile δ) (b : Slot) (q : Profile δ') (hr : 0 < radius) (price : Expense) :
    ∃ (u₀ : Atlas s c) (a : ℝ) (w : Window u₀ a) (D : Layout Fock.six)
      (L : ArrayClock p b s c a) (G : Geometry L.scan q radius)
      (P : Apparatus ρ w D) (R : Protocol P L (family G.line)),
      0 < a ∧ (∀ i, ‖L.site i‖ < radius) ∧
      budget R price ∧ Pair.Matched s (Pair.frame s) ∧
      (∀ h, ∀ u v : ℂ × ℂ, ⟪prepare R u h,prepare R v h⟫_ℂ =
        conj u.1 * v.1 + conj u.2 * v.2) ∧
      ∀ u ∈ amplitudes,
        (∀ h, prepare R u h ∈ particles ∧ ‖prepare R u h‖ = 1) ∧
        ∀ β : ScaleTT.Frame, Pair.Matched s β →
          (∀ B : Device, IsSelfAdjoint B → ‖B‖ ≤ 1 →
            Quotient.Relational β ρ w (prepare R u) (R.effects B) R.display) ∧
          Dynamics R β u := by
  obtain ⟨u₀⟩ := TorusAtlas.atlas_exists s hc
  obtain ⟨a,w⟩ := TorusAtlas.Clip.window_exists u₀
  obtain ⟨D⟩ := layout_exists Fock.six
  obtain ⟨L,hl⟩ := array_exists p b s hc w.pos.le hr
  obtain ⟨G⟩ := geometry_exists L.scan q hr
  obtain ⟨P,R,hp⟩ := affordable_code ρ w D L G hc price
  exact ⟨u₀,a,w,D,L,G,P,R,w.pos,hl,hp,fun _ => rfl,fun h u v => pairing R u v h,
    fun u hu => ⟨fun h => ⟨sparse R u h,normalized R hu h⟩,fun _ hm =>
      ⟨fun _ hs hb => relational R hm hu hs hb,dynamics R hc hm hu⟩⟩⟩

#print axioms gravitational_qubit

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
