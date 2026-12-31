import TorusCanonicalAutonomousRegister
/-! # Exact completion and recurrence, with a matching order cost -/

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


variable (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) (l v : ℝ) (k : ℕ)
    (g : ℕ → Reading a) (f : ℕ → ℕ → Reading a)

variable (base : Reading a) (x : Fock.Space)

theorem wave_recurrence (d : ℕ) : programWave d π = programWave d 0 := by
  have hw : Complex.exp (-Complex.I*π) = -1 := by
    rw [neg_mul,mul_comm,Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one]
  rw [neg_mul] at hw
  funext S
  simp [wave_coeff,high,low,hw]

theorem full_weight (k : ℕ) : working (height k) (programWave (bits k) (π/2)) = 0 := by
  apply Finset.sum_eq_zero
  intro S _
  split
  · rfl
  next hs =>
    rw [wave_probability,Real.sin_pi_div_two,one_pow,sub_self,zero_pow _,mul_zero]
    unfold bits; omega

theorem raster_serial : Serial Finset.card (constraint (raster R n q d y h β r t l v k g f base)) :=
  cube_serial ((route R n q d y h β r t l v k g f).rewire (cable R h β k base (g 0))) _

/-- Exact recurrence. The time window cannot be extended indefinitely. -/
theorem raster_return :
    runbook (raster R n q d y h β r t l v k g f base) π (blank R h k (R.live h β base x)) =
      blank R h k (R.live h β base x) := by
  rw [compiled_run,wave_recurrence,compiled_blank]

theorem raster_idle (τ : ℝ) :
    busyChance R h k (runbook (raster R n q d y h β r t l v k g f base) τ (blank R h k (R.live h β base x))) =
      working (height k) (programWave (bits k) τ) * ‖x‖^2 := by
  rw [compiled_run,busyChance,compiled,display_none,R.live_norm]

theorem raster_complete :
    busyChance R h k (runbook (raster R n q d y h β r t l v k g f base) (π/2) (blank R h k (R.live h β base x))) = 0 :=
  (raster_idle R n q d y h β r t l v k g f base x (π/2)).trans (by rw [full_weight,zero_mul])

/-- Tight linear order in the required register depth, allowing any
choice of the zero of energy on the lower-bound side. -/
theorem raster_cost (hx : ‖x‖ = 1) (e₀ : ℝ) :
    let G := constraint (raster R n q d y h β r t l v k g f base)
    (height k : ℝ) ≤ ‖G - (e₀:ℂ) • 1‖ / 2 * (π/2) ∧
    ‖G‖/2 ≤ 6 * height k := by
  have hb : ‖blank R h k (R.live h β base x)‖ = 1 := by
    rw [←compiled_blank R n q d y h β r t l v k g f base x,compiled_norm R n q d y h β r t l v k g f base x (wave_probability _ _),hx]
  have hn := necessary R h k _ (raster_serial R n q d y h β r t l v k g f base) (constraint_self _)
    _ hb (π/2) e₀
  change (height k : ℝ) * (1 - busyChance R h k
    (runbook (raster R n q d y h β r t l v k g f base) (π/2) (blank R h k (R.live h β base x)))) ≤ _ at hn
  rw [raster_complete,sub_zero,mul_one,abs_of_pos (by positivity)] at hn
  refine ⟨hn,?_⟩
  have he : ‖constraint (raster R n q d y h β r t l v k g f base)‖ ≤ (4 * bits k : ℝ) :=
    cube_norm_bound ((route R n q d y h β r t l v k g f).rewire (cable R h β k base (g 0))) _
  refine le_trans (div_le_div_of_nonneg_right he (by positivity : (0:ℝ) ≤ 2)) ?_
  unfold bits
  push_cast
  exact le_of_eq (by ring)

#print axioms wave_recurrence
#print axioms full_weight
#print axioms raster_serial
#print axioms raster_return
#print axioms raster_idle
#print axioms raster_complete
#print axioms raster_cost

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
