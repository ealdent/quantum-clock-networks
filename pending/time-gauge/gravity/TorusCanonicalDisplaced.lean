import TorusCanonicalArray

/-! # One growing displacement bounds the error of every intervention -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c} {K : Set Fock.Space} {ε C : ℝ}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (J : Reserve E)

open ADM.Slice (X)
open ADM.Slice.WaveSharp (phase phase_norm phase_add angle)
open Smear (Profile)
open Scalar (omega)
open HJ.Flow (hubble)
open Measurement (epoch epoch_gap)
open scoped Real
namespace Spectrum
variable {δ r t d : ℝ} {b : Slot} {p : Profile δ} {m : Fock.Mode}

open Pair.Sample (ev IsPOVM)
open Trials (Record empirical risk weight)
open scoped BigOperators Classical
variable {A : Finset Site} {ρ w J} {D : Layout J} (P : Apparatus ρ w D)
variable {N count : ℝ → ℕ} {n : ℕ} {radius : ℝ}

variable (L : ArrayClock p b s c a)

def displacement (n : ℕ) := ((n:ℝ)+1)^2

theorem displacement_pos (n : ℕ) : 0 < displacement n := by unfold displacement; positivity

def ArrayClock.strike (n : ℕ) := L.strength / displacement n

def ArrayClock.launch (h : ℝ) (n : ℕ) :=
  L.scan.ready P h (displacement n)

def ArrayClock.recorded (h : ℝ) (n : ℕ) (β : ScaleTT.Frame) (t : Reading a) :=
  L.scan.live P h (displacement n) β t

def ArrayClock.operators (h : ℝ) (k n : ℕ) :=
  step P p b L.site k h (L.strike n)

theorem ArrayClock.full (h : ℝ) (k n : ℕ) :
    ∑ i, star (L.operators P h k n i) * L.operators P h k n i = 1 := step_complete ..

def ArrayClock.Resolved (h : ℝ) (k n : ℕ) : Prop :=
  ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a, ∀ i,
    P.measurement.fireGap k p b (L.site i) h β t (L.strike n) (L.scan.beam (displacement n)) <
      1 / displacement n

theorem ArrayClock.resolve (hp : P.measurement.Fires p b N) (n : ℕ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, L.Resolved P h (N h) n := by
  filter_upwards [hp |L.strike n| (Set.finite_range L.site).isCompact
    (isCompact_singleton (x := L.scan.beam (displacement n)))
    (one_div_pos.mpr (displacement_pos n))] with h hh β hb t i
  exact hh β hb _ rfl t _ ⟨i,rfl⟩ _ le_rfl

def ArrayClock.noise := 1 + vacuumWidth p b * L.strength

theorem ArrayClock.noise_pos : 0 < L.noise :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (norm_nonneg _) L.pos.le)

theorem ArrayClock.error {h : ℝ} {k : ℕ} (hr : L.Resolved P h k n)
    {β : ScaleTT.Frame} (hb : Pair.Matched s β) (t : Reading a) (x : Chip) :
    ‖L.operators P h k n x (L.recorded P h n β t) -
      amplitude (L.expectation t) x • L.recorded P h n β t‖ ≤ L.noise / displacement n := by
  have hx := L.scan.step_error P L.site k h (displacement n) (L.strike n) β t x
  have hd := displacement_pos n
  have he : L.strike n * displacement n = L.strength := div_mul_cancel₀ _ hd.ne'
  rw [he] at hx
  refine hx.trans ((add_le_add (hr β hb t x.1).le le_rfl).trans ?_)
  rw [ArrayClock.strike,abs_of_pos (div_pos L.pos hd),ArrayClock.noise]
  exact le_of_eq (by ring)

#print axioms displacement_pos
#print axioms ArrayClock.full
#print axioms ArrayClock.resolve
#print axioms ArrayClock.noise_pos
#print axioms ArrayClock.error

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
