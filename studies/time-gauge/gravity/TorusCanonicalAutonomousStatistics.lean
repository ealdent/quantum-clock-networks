import TorusCanonicalAutonomousMixture
/-! # Entire tape and port comparison for the physical measurement -/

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

/-- The limiting comparison retains the actual ideal first-passage tape
law for this mesh. Its two ports use the earlier probe's output state. -/
def blueprint (o : Reports R h k) : ℝ :=
  ∑ i, ‖z i‖^2 * Trigger.reference R q d y h r t l v k (line ha (θ i) k) (following ha (θ i) k) x o

theorem blueprint_marginal (hz : ∑ i, ‖z i‖^2 = 1) (B : Set (Fin 2 × Fin 2)) :
    (∑ o : Reports R h k, if (o.1.2,o.2.2) ∈ B then
      blueprint R q d y h r t l v k ha θ z x o else 0) = flags q d y s c r t l v x B := by
  calc
    _ = ∑ i, ‖z i‖^2 * ∑ o : Reports R h k,
        if (o.1.2,o.2.2) ∈ B then Trigger.reference R q d y h r t l v k (line ha (θ i) k) (following ha (θ i) k) x o else 0 := by
      simp_rw [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun o _ => ?_
      split
      · rfl
      simp only [mul_zero,Finset.sum_const_zero]
    _ = _ := by
      have e (b : Prop) [Decidable b] (u v : ℝ) :
          (if b then u*v else 0) = u * (if b then v else 0) := by split <;> simp
      simp_rw [sum_logs R h k]
      simp only [Trigger.reference,e,← Finset.mul_sum,← Finset.sum_mul,mass_one,mul_one,one_mul,flags,hz]

theorem event_gap (hz : ∑ i, ‖z i‖^2 = 1) (B : Set (Fin 2 × Fin 2)) :
    |event R n q d y h β r t l v k ha θ z x B - flags q d y s c r t l v x B| ≤
      ∑ o, |seen R n q d y h β r t l v k ha θ z x (some o) - blueprint R q d y h r t l v k ha θ z x o| := by
  rw [event,←blueprint_marginal R q d y h r t l v k ha θ z x hz B,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => ?_)
  split
  · exact le_rfl
  · rw [sub_zero,abs_zero]; exact abs_nonneg _

theorem stored_gap (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1)
    (H : ∀ i, Accurate R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x ε) :
    ∑ o, |seen R n q d y h β r t l v k ha θ z x (some o) - blueprint R q d y h r t l v k ha θ z x o| ≤
      busy (Step k) (extra k) + 3*ε := by
  simp_rw [seen_complete,blueprint]
  refine mix_limit hz (fun i => Trigger.weight R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x)
    (fun i => Trigger.reference R q d y h r t l v k (line ha (θ i) k) (following ha (θ i) k) x) ?_ ?_ fun i => (H i).guard_joint.le
  · intro i o
    change 0 ≤ Trigger.weight R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x o
    rw [Trigger.weight,Successive.born]
    positivity
  · intro i
    rw [weight_total,hx,one_pow]

#print axioms blueprint_marginal
#print axioms event_gap
#print axioms stored_gap

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
