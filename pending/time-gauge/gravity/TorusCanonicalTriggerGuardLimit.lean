import TorusCanonicalTriggerGuardCost
/-! # Trigger-only measurements approach the same joint law -/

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

/-- Probability of the two actual ports belonging to B.
No conditioning on success occurs in this marginal. On timeout the idle
instrument writes a deterministic zero to any unused port. -/
def outputs (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ)
    (k : ℕ) (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) (x : Fock.Space)
    (B : Set (Fin 2 × Fin 2)) : ℝ :=
  ∑ o : Reports R h k, if (o.1.2,o.2.2) ∈ B then weight R n q d y h β r t l v k g f x o else 0

theorem Accurate.guard_joint (H : Accurate R n q d y h β r t l v k g f x ε) :
    ∑ o, |weight R n q d y h β r t l v k g f x o -
      reference R q d y h r t l v k g f x o| < 3*ε := by
  have hh := (guard_cost R n q d y h β r t l v k g f x (spacing a k)).trans_lt
    (mul_lt_mul_of_pos_left H.timing (by norm_num : (0:ℝ)<2))
  refine lt_of_le_of_lt ?_ ((add_lt_add hh H.records).trans_eq (by ring : 2*ε+ε=3*ε))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _

theorem Accurate.outputs (H : Accurate R n q d y h β r t l v k g f x ε)
    (B : Set (Fin 2 × Fin 2)) :
    |Trigger.outputs R n q d y h β r t l v k g f x B - flags q d y s c r t l v x B| < 3*ε := by
  have hh := (guard_cost R n q d y h β r t l v k g f x (spacing a k)).trans_lt
    (mul_lt_mul_of_pos_left H.timing (by norm_num : (0:ℝ)<2))
  refine (abs_sub_le _ (Trigger.ports R n q d y h β r t l v k g f x B) _).trans_lt ?_
  rw [show 3*ε = 2*ε+ε by ring]
  refine add_lt_add (lt_of_le_of_lt ?_ hh) (H.ports B)
  rw [Trigger.outputs,Trigger.ports,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => ?_)
  split
  · exact le_rfl
  · rw [sub_zero,abs_zero]; exact abs_nonneg _

#print axioms Accurate.guard_joint
#print axioms Accurate.outputs

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
