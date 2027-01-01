import TorusCanonicalAutonomousDisturbance
import TorusCanonicalAutonomousReadout
/-! # A coherent comparison on the whole enlarged Hilbert space -/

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
set_option maxHeartbeats 1900000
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

def form (k : ℕ) : View → Face (bits k) → ℂ
  | .stationary => fun _ => factor (Face (bits k))
  | .running τ _ => programWave (bits k) τ

theorem form_good (k : ℕ) (ψ : View) :
    ∃ p' ∈ Icc (1/2:ℝ) 1, Binomial (form k ψ) p' := by
  cases ψ with
  | stationary => exact ⟨_,⟨le_rfl,by norm_num⟩,uniform_mean _⟩
  | running τ hτ => exact ⟨_,open_interval τ hτ,wave_probability _ _⟩

theorem presented_eq (ψ : View) :
    presented R n q d y h β r t l v k ha θ z x ψ = assembled R n q d y h β r t l v k ha θ z x (form k ψ) := by
  cases ψ with
  | stationary => rfl
  | running τ _ => exact powered_eq R n q d y h β r t l v k ha θ z x τ

/-- The comparison vector keeps both quantum ports, both sets of tapes,
the phase register and the remaining gravitational signal. Its unfinished
components are set to zero. -/
def predicted (ψ : View) : Deck φ (Console R h k) :=
  cloud z fun i => deposit R h k (form k ψ)
    (post R q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x)

theorem present_gap (ψ : View) (hz : ∑ i, ‖z i‖^2 = 1) (hx : ‖x‖ = 1)
    (H : ∀ i, Accurate R n q d y h β r t l v k (line ha (θ i) k) (following ha (θ i) k) x ε) :
    ‖presented R n q d y h β r t l v k ha θ z x ψ - predicted R q d y h β r t l v k ha θ z x ψ‖^2 ≤
      ceiling k + (8*ε + 2*ε^2) := by
  obtain ⟨p',hp,hu⟩ := form_good k ψ
  rw [presented_eq,assembled,predicted,PiLp.norm_sq_eq_of_L2]
  refine le_trans (b := ∑ i, ‖z i‖^2 * (ceiling k + (8*ε + 2*ε^2))) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [PiLp.sub_apply,cloud_at,cloud_at,←smul_sub,norm_smul,mul_pow]
    exact mul_le_mul_of_nonneg_left (accurate_gap (baseline ha) hu hp hx (H i)).le (sq_nonneg _)
  rw [←Finset.sum_mul,hz,one_mul]

#print axioms form_good
#print axioms presented_eq
#print axioms present_gap

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
