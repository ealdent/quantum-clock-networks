import TorusCanonicalDisplaced

/-! # Single-system failure probability, including all intermediate state updates -/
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

/-- Exact probability of a record predicate after n successive interventions
on a single input. -/
def ArrayClock.chance (h : ℝ) (k : ℕ) (β : ScaleTT.Frame) (t : Reading a)
    (bad : Record Chip n → Prop) :=
  ev (L.recorded P h n β t) (Cascade.event (L.operators P h k n) bad)

theorem ArrayClock.compare {h : ℝ} {k : ℕ} (hr : L.Resolved P h k n)
    {β : ScaleTT.Frame} (hb : Pair.Matched s β) (t : Reading a)
    (bad : Record Chip n → Prop) :
    |L.chance P h k β t bad - risk (idealProb (L.expectation t)) bad| ≤
      (n:ℝ) * 10 * (L.noise / displacement n) := by
  have h₁ := Cascade.event_bound (L.full P h k n) (L.scan.live_unit P h (displacement n) β t)
    (amp_prob (L.expectation t)) (div_pos L.noise_pos (displacement_pos n)).le
    (L.error P hr hb t) bad
  rw [show (Fintype.card Chip:ℝ) = 10 by simp [Chip]] at h₁
  exact h₁

theorem ArrayClock.disturbance (hn : 0 < n) :
    (n:ℝ) * 10 * (L.noise / displacement n) ≤ 10 * L.noise / n := by
  rw [← mul_div_assoc,div_le_div_iff₀ (displacement_pos _) (by positivity)]
  have he : (n:ℝ)^2 ≤ displacement n := by
    unfold displacement
    nlinarith only [show (0:ℝ) ≤ n by positivity]
  linarith only [mul_le_mul_of_nonneg_left he L.noise_pos.le]

theorem ArrayClock.exponential {h : ℝ} {k : ℕ} (hr : L.Resolved P h k n)
    {β : ScaleTT.Frame} (hb : Pair.Matched s β) (t : Reading a) (hn : 0 < n)
    (he : 0 < ε) :
    L.chance P h k β t (fun x : Record Chip n => L.bad ε t x) ≤
      20 * Real.exp (-2 * (n:ℝ) * L.margin ε ^ 2) + 10 * L.noise / n := by
  have hh := (le_abs_self _).trans ((L.compare P hr hb t (fun x => L.bad ε t x)).trans
    (L.disturbance hn))
  linarith only [L.ideal_exponential he t hn,hh]

def ArrayClock.expense (ε : ℝ) := 1 / L.margin ε ^ 2 + 10 * L.noise

theorem ArrayClock.bound {h : ℝ} {k : ℕ} (hr : L.Resolved P h k n)
    {β : ScaleTT.Frame} (hb : Pair.Matched s β) (t : Reading a) (hn : 0 < n)
    (he : 0 < ε) :
    L.chance P h k β t (fun x : Record Chip n => L.bad ε t x) ≤ L.expense ε / n := by
  have hh := (le_abs_self _).trans ((L.compare P hr hb t (fun x => L.bad ε t x)).trans
    (L.disturbance hn))
  rw [ArrayClock.expense,add_div,div_div,mul_comm (_ ^ 2)]
  linarith only [L.ideal_risk he t hn,hh]

#print axioms ArrayClock.compare
#print axioms ArrayClock.disturbance
#print axioms ArrayClock.exponential
#print axioms ArrayClock.bound

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
