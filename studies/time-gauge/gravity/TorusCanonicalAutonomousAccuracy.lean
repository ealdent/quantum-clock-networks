import TorusCanonicalAutonomousTiming
/-! # Statistics and tape error for the installed apparatus -/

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


variable {φ : Type} [Fintype φ]
variable (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (k : ℕ)
    (ha : 0 < a) (θ : φ → ℝ) (z : φ → ℂ) (x : Fock.Space)

open scoped Classical

theorem failure_bound (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1)
    (hθ : ∀ i, Phase a (θ i)) (hk : 2 ≤ k) (he : 0 ≤ ε)
    (H : ∀ i, Accurate R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x ε) :
    failure R n q d y h β r t l v k ha θ z x ≤ busy (Step k) (extra k) + ε := by
  let p (i : φ) (o : Reports R h k) :=
    if accepted R h r t k o then (0:ℝ) else Trigger.weight R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x o
  have hsum : (∑ i, ‖z i‖^2 * ∑ o, p i o) ≤ ε := by
    exact average_bound hz fun i => (miss_single R n q d y h β r t l v k ha x (hθ i) hk).trans
      (H i).timing.le
  rw [failure,seen_busy R n q d y h β r t l v k ha θ z x hz hx]
  refine add_le_add_left (le_trans ?_ ((mul_le_mul_of_nonneg_left hsum (success_mem (Step k)
    (extra k)).1).trans (mul_le_of_le_one_left he (success_mem _ _).2))) _
  apply le_of_eq
  simp_rw [seen_complete,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  unfold p
  split
  · simp only [mul_zero,Finset.sum_const_zero]
  rfl

/-- The failure flag includes attempts to read while the computer is
busy. The port probabilities and full record bound are unconditional. -/
structure Reliable (η : ℝ) : Prop where
  failure_small : failure R n q d y h β r t l v k ha θ z x < η
  law : seen R n q d y h β r t l v k ha θ z x none +
    ∑ o, |seen R n q d y h β r t l v k ha θ z x (some o) - blueprint R q d y h r t l v k ha θ z x o| < η
  ports : ∀ B : Set (Fin 2 × Fin 2),
    |event R n q d y h β r t l v k ha θ z x B - flags q d y s c r t l v x B| < η

theorem reliable_of_accurate (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1)
    (hθ : ∀ i, Phase a (θ i)) (hk : 2 ≤ k) (he : 0 < ε)
    (hsmall : busy (Step k) (extra k) < ε/5)
    (H : ∀ i, Accurate R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x (ε/5)) :
    Reliable R n q d y h β r t l v k ha θ z x ε := by
  have hj := stored_gap R n q d y h β r t l v k ha θ z x hz hx H
  refine ⟨(failure_bound R n q d y h β r t l v k ha θ z x hz hx hθ hk (by positivity) H).trans_lt
    (by linarith),?_,fun B => (event_gap R n q d y h β r t l v k ha θ z x hz B).trans_lt (by linarith)⟩
  rw [seen_busy R n q d y h β r t l v k ha θ z x hz hx]
  linarith

#print axioms failure_bound
#print axioms reliable_of_accurate

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
