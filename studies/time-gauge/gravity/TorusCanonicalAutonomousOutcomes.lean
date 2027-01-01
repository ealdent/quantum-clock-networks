import TorusCanonicalAutonomousInstallation
/-! # Unconditional port statistics without postselection -/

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

def event (B : Set (Fin 2 × Fin 2)) : ℝ :=
  ∑ o : Reports R h k, if (o.1.2,o.2.2) ∈ B then seen R n q d y h β r t l v k ha θ z x (some o) else 0

theorem event_eq (B : Set (Fin 2 × Fin 2)) :
    event R n q d y h β r t l v k ha θ z x B = success (Step k) (extra k) *
      ∑ i, ‖z i‖^2 * outputs R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x B := by
  unfold event outputs
  simp_rw [seen_complete,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  split
  · rfl
  · simp only [mul_zero,Finset.sum_const_zero]

omit [Fintype φ] in
theorem outputs_unit (hx : ‖x‖ = 1) (B : Set (Fin 2 × Fin 2))
    (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a) :
    Trigger.outputs R n q d y h β r t l v k g f x B ∈ Set.Icc (0:ℝ) 1 := by
  have hw := weight_total R n q d y h β r t l v k g f x
  rw [hx,one_pow] at hw
  have hn (o : Reports R h k) : 0 ≤ Trigger.weight R n q d y h β r t l v k g f x o := by
    rw [Trigger.weight,Successive.born]
    positivity
  unfold Trigger.outputs
  constructor
  · exact Finset.sum_nonneg fun i _ => by split <;> first | exact hn i | exact le_rfl
  · exact (Finset.sum_le_sum fun i _ => by split <;> first | exact le_rfl | exact hn i).trans hw.le

theorem event_all (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1) :
    event R n q d y h β r t l v k ha θ z x Set.univ = success (Step k) (extra k) := by
  rw [event_eq]
  simp only [outputs,mem_univ,if_true,weight_total,hx,one_pow,mul_one,hz]

theorem event_mass (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1) :
    seen R n q d y h β r t l v k ha θ z x none + event R n q d y h β r t l v k ha θ z x Set.univ = 1 := by
  rw [event_all _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz hx,seen_busy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz hx]
  exact weights _ _

#print axioms event_eq
#print axioms outputs_unit
#print axioms event_all
#print axioms event_mass

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
