import TorusCanonicalAutonomousEncoding
/-! # Autonomous gravitational timing requires an increasing program resource -/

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


open scoped Classical

/-- A single timetable suffices. The same reader and stationary dynamics
work for all the addresses. Reading the register itself is not allowed.
Only the first stopping index on the retained tapes is used. -/
theorem phase_information (H : Ready R N q d y C K) (hK : IsCompact K) (ha : 0 < a)
    (he : 0 < ε) (h₀ : 0 ≤ r.val) (hr : r.val ≤ a/10)
    (ht : t.val ≤ a/3) (hd : r.val < t.val) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 2 ≤ ticks R h ∧
    ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x ∈ K, ‖x‖ = 1 →
    ∀ l v : ℝ, |l| ≤ C → |v| ≤ C → ∀ ψ : View,
      let k := ticks R h
      let X := sender R (N h) q d y h β r t l v k ha x ψ
      (∀ j, ‖X j‖ = 1 ∧
        1 - ε < readFirst R h k (X j) (indices r k (distinguish a k j))) ∧
      memoryCost R h k X ε := by
  filter_upwards [on_mesh H hK ha (by positivity : 0 < ε/4) h₀ hr ht hd,
      (ceiling_small R).eventually (gt_mem_nhds (by positivity : 0 < ε/4))]
    with h hh hb
  refine ⟨hh.1,?_⟩
  intro β hm x hx hn l v hl hv ψ
  let k := ticks R h
  let X := sender R (N h) q d y h β r t l v k ha x ψ
  have hy (j : Address k) : 1 - ε < readFirst R h k (X j) (indices r k (distinguish a k j)) := by
    have hθ : Phase a (distinguish a k j) :=
      preset_phase ha (by have := hh.1; unfold k; omega) _
    exact lt_trans (by linarith only [hb])
      (readFirst_high (ψ:=ψ) (j:=j) hn hh.1 ((hh.2 _ hθ).2 β hm x hx hn l v hl hv))
  refine ⟨fun j => ⟨?_,hy j⟩,memoryCost_of_windows ha hh.1 X hy⟩
  exact presented_norm R (N h) q d y h β r t l v k ha (preset a k) (codeword k j) x ψ
    (codeword_mass k j) hn

theorem address_growth (R : Protocol P L Y) :
    Tendsto (fun h => Fintype.card (Address (ticks R h))) (𝓝[>] (0:ℝ)) atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [(ticks_large R).eventually (eventually_ge_atTop (70*n))] with h hh
  rw [show Fintype.card (Address (ticks R h)) = _ from Fintype.card_fin _]
  omega

#print axioms phase_information
#print axioms address_growth

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
