import TorusCanonicalTriggerGuardState
/-! # The observed reaction index distinguishes unknown starts even without fallback -/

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

open scoped Classical

def logged (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (x : Fock.Space) (S : Set ℕ) : ℝ :=
  ∑ o : Reports R h k, weight R n q d y h β r t l v k g f x o *
    (if mark o.1.1 ∈ S then 1 else 0)

theorem Accurate.logged (H : Accurate R n q d y h β r t l v k g f x ε) (S : Set ℕ) :
    |Trigger.logged R n q d y h β r t l v k g f x S -
       firstIn R n q d y h β r t l v k g f x S| < 2*ε := by
  refine lt_of_le_of_lt ?_ ((guard_cost R n q d y h β r t l v k g f x (spacing a k)).trans_lt
    (mul_lt_mul_of_pos_left H.timing (by norm_num : (0:ℝ)<2)))
  rw [Trigger.logged,firstIn,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => ?_)
  split <;> simp

/-- The recorded index distributions separate whenever the unknown initial
phases are different. In particular no single elapsed waiting time chosen
before the experiment explains the first intervention in both cases. -/
theorem different_stops (H : Ready R N q d y C K) (hK : IsCompact K) (ha : 0 < a)
    (he : 0 < ε) (h₀ : 0 ≤ r.val) (hr : r.val ≤ a/10)
    (ht : t.val ≤ a/3) (hd : r.val < t.val)
    {θ φ : ℝ} (hθ : Phase a θ) (hφ : Phase a φ) (hne : θ ≠ φ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 → ∀ l v : ℝ, |l| ≤ C → |v| ≤ C →
      let k := ticks R h
      let S := indices r k θ
      1-ε < logged R (N h) q d y h β r t l v k (line ha θ k) (following ha θ k) x S ∧
        logged R (N h) q d y h β r t l v k (line ha φ k) (following ha φ k) x S < ε := by
  have he₀ : 0 < ε/3 := by positivity
  filter_upwards [on_mesh H hK ha he₀ h₀ hr ht hd,
    different_ticks H hK ha he₀ h₀ hr ht hd hθ hφ hne] with h hh hi β hm x hx hn l v hl hv
  have ho := hi β hm x hx hn l v hl hv
  have hf := ((hh.2 θ hθ).2 β hm x hx hn l v hl hv).logged (indices r (ticks R h) θ)
  have hg := ((hh.2 φ hφ).2 β hm x hx hn l v hl hv).logged (indices r (ticks R h) θ)
  constructor
  · linarith only [ho.1,(abs_lt.mp hf).1]
  · linarith only [ho.2,(abs_lt.mp hg).2]

#print axioms Accurate.logged
#print axioms different_stops

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
