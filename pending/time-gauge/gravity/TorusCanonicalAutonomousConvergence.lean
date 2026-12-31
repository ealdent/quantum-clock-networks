import TorusCanonicalAutonomousState
/-! # Strong simulation of the stopped two-stage state -/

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
set_option maxHeartbeats 1450000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}


/-- Control the entire vector, rather than only the two-port marginal.
The induced comparison is uniform even when the phase register grows. -/
theorem coherent (H : Ready R N q d y C K) (hK : IsCompact K) (ha : 0 < a)
    (he : 0 < ε) (h₀ : 0 ≤ r.val) (hr : r.val ≤ a/10)
    (ht : t.val ≤ a/3) (hd : r.val < t.val) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 → ∀ l v : ℝ, |l| ≤ C → |v| ≤ C →
      ∀ (φ : Type) [Fintype φ] (θ : φ → ℝ) (z : φ → ℂ), (∀ i, Phase a (θ i)) →
      ∑ i, ‖z i‖^2 = 1 → ∀ ψ : View,
        ‖presented R (N h) q d y h β r t l v (ticks R h) ha θ z x ψ -
          predicted R q d y h β r t l v (ticks R h) ha θ z x ψ‖ < ε := by
  let δ := min 1 (ε^2/12)
  have hp : 0 < δ := by unfold δ; positivity
  have he₁ : δ ≤ 1 := min_le_left _ _
  have he₂ : δ ≤ ε^2/12 := min_le_right _ _
  filter_upwards [on_mesh H hK ha hp h₀ hr ht hd,
      (ceiling_small R).eventually (gt_mem_nhds hp)]
    with h hh hb β hm x hx hn l v hl hv φ _ θ z hθ hz ψ
  have hgap := present_gap R (N h) q d y h β r t l v (ticks R h) ha θ z x ψ hz hn
    (fun i => (hh.2 _ (hθ i)).2 β hm x hx hn l v hl hv)
  apply (sq_lt_sq₀ (norm_nonneg _) he.le).mp
  refine lt_of_le_of_lt hgap ?_
  nlinarith only [hb,hp,he₂,mul_le_mul_of_nonneg_left he₁ hp.le]

#print axioms coherent

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
