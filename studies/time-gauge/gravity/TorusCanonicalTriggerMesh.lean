import TorusCanonicalTriggerUniform
import TorusCanonicalTriggerCover
/-! # An ordered two-trigger experiment with an unknown initial phase -/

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

variable {θ : ℝ}

theorem line_origin (ha : 0 < a) (hθ : Phase a θ) (hk : 2 ≤ k) :
    (line ha θ k 0).val = θ := by
  rw [line_val ha hθ hk (Nat.zero_le _)]
  simp

/-- The true separation is strictly positive on every record, including
failed reads and timeout, and is inferred from the second stopping index. -/
theorem elapsed_on_record (ha : 0 < a) (hθ : Phase a θ) (hk : 2 ≤ k)
    (o : Reports R h k) :
    let i := mark o.1.1
    let j := mark o.2.1
    (following ha θ k i j).val - (line ha θ k i).val = tick a k * (1 + j) ∧
      (line ha θ k i).val < (following ha θ k i j).val := by
  refine ⟨?_,handoff ha hθ hk (mark_le _) (mark_le _)⟩
  rw [following_val ha hθ hk (mark_le _) (mark_le _)]
  ring

/-- The grid spacing is prearranged. Both intervention times are outputs
of the monitoring rule. No prior, reset, or supplied initial phase occurs
in the rule. The estimates hold uniformly over admissible phases. -/
theorem on_mesh (H : Ready R N q d y C K) (hK : IsCompact K) (ha : 0 < a)
    (he : 0 < ε) (h₀ : 0 ≤ r.val) (hr : r.val ≤ a/10)
    (ht : t.val ≤ a/3) (hd : r.val < t.val) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 2 ≤ ticks R h ∧ ∀ θ, Phase a θ →
      Windows r t (spacing a (ticks R h)) (ticks R h)
        (line ha θ (ticks R h)) (following ha θ (ticks R h)) ∧
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x ∈ K, ‖x‖ = 1 →
      ∀ l v : ℝ, |l| ≤ C → |v| ≤ C →
        Accurate R (N h) q d y h β r t l v (ticks R h)
          (line ha θ (ticks R h)) (following ha θ (ticks R h)) x ε := by
  filter_upwards [windows_eventually R ha h₀ hr ht hd,
    uniform H hK ha he] with h hw hh
  exact ⟨hw.1,fun θ hθ => ⟨hw.2 θ hθ,fun β hm x hx hn l v hl hv =>
    hh β hm x hx hn r t l v hl hv _ _ (hw.2 θ hθ)⟩⟩

#print axioms line_origin
#print axioms elapsed_on_record
#print axioms on_mesh

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
