import TorusCanonicalTriggerEvents
import TorusCanonicalTriggerCost
import TorusCanonicalTriggerModulus
/-! # Uniform triggered state change and port law on any two ordered bracketing grids -/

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
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}

/-- The entire stopping record asymptotically factors from the changed-state
port pair. `timing` counts every timeout, including the mandatory fallback.
The outputs are compared as unnormalized vectors with all tape phases. -/
structure Accurate (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (x : Fock.Space) (ε : ℝ) : Prop where
  timing : alarms R n q d y h β r t l v k g f x (spacing a k) < ε
  state : ∑ o, ‖run R n q d y h β r t l v k g f o (R.live h β (g 0) x) -
    post R q d y h β r t l v k g f x o‖^2 < ε^2
  records : ∑ o, |prob R n q d y h β r t l v k g f x o -
    reference R q d y h r t l v k g f x o| < ε

theorem Accurate.ports (H : Accurate R n q d y h β r t l v k g f x ε)
    (B : Set (Fin 2 × Fin 2)) :
    |ports R n q d y h β r t l v k g f x B - flags q d y s c r t l v x B| < ε :=
  (ports_bound ..).trans_lt H.records

/-- No dependence of the accuracy schedule on the initial phase, grid,
thresholds, state in K, matched frame, or bounded strengths. -/
theorem uniform (H : Ready R N q d y C K) (hK : IsCompact K) (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 → ∀ r t : Reading a, ∀ l v : ℝ, |l| ≤ C → |v| ≤ C →
      ∀ (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a), Windows r t (spacing a (ticks R h)) (ticks R h) g f →
        Accurate R (N h) q d y h β r t l v (ticks R h) g f x ε := by
  have he₀ : 0 < ε/2 := by positivity
  obtain ⟨ζ,hζ,hst⟩ := stable_uniform q d y s c a C hK he₀
  filter_upwards [H.near,(ticks_large R).eventually (eventually_gt_atTop 0),
    (spacing_small R).eventually (gt_mem_nhds hζ),
    (cost_small R).eventually (gt_mem_nhds he₀)] with h hh hk hζ' hcost β hm x hx hn r t l v
      hl hv g f hw
  have hp : 0 < R.steps h := (lt_of_lt_of_le (by positivity) (ticks_four R h))
  have hpos : 0 < spacing a (ticks R h) := by unfold spacing; positivity
  have ht := hst _ hζ' x hx r t l v hl hv
  have hb := (cost_bound R h ha hk (ticks_four R h)).trans_lt hcost
  have hr : 0 ≤ (ticks R h:ℝ) * risk R h (spacing a (ticks R h)) :=
    mul_nonneg (by positivity) (risk_nonneg ..)
  have hbo := budget_nonneg R h (ticks R h)
  refine ⟨(late_bound hh H.reach hm hx hn hl hv hp hw hpos).trans_lt ?_,
    (history hh H.reach hm hx r t hl hv (ticks R h) g f).trans_lt ?_,
    (full_bound hh H.reach hm hx hn hl hv hp hw hpos he₀.le ht).trans_lt ?_⟩
  · linarith
  · exact pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
  · linarith

#print axioms Accurate.ports
#print axioms uniform

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
