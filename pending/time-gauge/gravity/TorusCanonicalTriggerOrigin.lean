import TorusCanonicalTriggerIndex
/-! # The elapsed wait cannot be replaced by a prearranged one -/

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

open scoped Classical

/-- The first stop log itself distinguishes two possible start phases.
The probe, thresholds, preparation and sampling period remain fixed. -/
theorem different_ticks (H : Ready R N q d y C K) (hK : IsCompact K) (ha : 0 < a)
    (he : 0 < ε) (h₀ : 0 ≤ r.val) (hr : r.val ≤ a/10)
    (ht : t.val ≤ a/3) (hd : r.val < t.val)
    {θ φ : ℝ} (hθ : Phase a θ) (hφ : Phase a φ) (hne : θ ≠ φ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 → ∀ l v : ℝ, |l| ≤ C → |v| ≤ C →
      let k := ticks R h
      let S := indices r k θ
      1-ε < firstIn R (N h) q d y h β r t l v k (line ha θ k) (following ha θ k) x S ∧
        firstIn R (N h) q d y h β r t l v k (line ha φ k) (following ha φ k) x S < ε := by
  have hp : 0 < |θ-φ| / 4 := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  filter_upwards [on_mesh H hK ha he h₀ hr ht hd,
    (spacing_small R).eventually (gt_mem_nhds hp)] with h hh hb β hm x hx hn l v hl hv
  have hsep := indices_disjoint r (θ:=θ) (φ:=φ) (k:=ticks R h) (by linarith only [hb])
  have hf := (hh.2 θ hθ).2 β hm x hx hn l v hl hv
  have hg := (hh.2 φ hφ).2 β hm x hx hn l v hl hv
  constructor
  · have hu := hf.first hθ hh.1 hn (S:=indices r (ticks R h) θ) (Or.inl rfl)
      (fun _ hi => if_pos hi)
    linarith only [(abs_lt.mp hu).1]
  · have hu := hg.first hφ hh.1 hn (S:=indices r (ticks R h) θ) (Or.inr rfl)
      (fun _ hi => if_neg (fun hj => Set.disjoint_left.mp hsep hj hi))
    simpa only [sub_zero] using (abs_lt.mp hu).2

#print axioms different_ticks

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
