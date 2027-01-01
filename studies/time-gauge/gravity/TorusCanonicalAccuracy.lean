import TorusCanonicalEstimator
import TorusCanonicalTrials

/-! # Uniform accuracy from independent repetitions of the physical measurement -/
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

open Pair.Sample (yes no yes_no yes_sa no_sa yes_pos no_pos ev ev_real IsPOVM)
open scoped BigOperators
variable {A : Finset Site}

variable {ρ w J} {D : Layout J} (P : Apparatus ρ w D) (S : Scan p b)

open Trials (Record empirical risk weight)
variable {read : Estimator a} {n : ℕ}

def miss (read : Estimator a) (n : ℕ) (t : Reading a) (ε : ℝ)
    (x : Record (Fin 8) n) := ε ≤ |t.val - (read (empirical x)).val|

def Scan.loss (read : Estimator a) (n : ℕ) (h : ℝ) (β : ScaleTT.Frame)
    (t : Reading a) (ε : ℝ) :=
  risk (S.outcome P h β t) (miss read n t ε)

def Scan.tolerance (s c a ε : ℝ) := ε / (2 * S.sensitivity s c a)

theorem Scan.tolerance_pos (s a : ℝ) (hc : c ≠ 0) (he : 0 < ε) :
    0 < S.tolerance s c a ε :=
  div_pos he (mul_pos (by norm_num) (S.sensitivity_pos s a hc))

theorem Scan.correct (hc : c ≠ 0) (hf : S.Nearest s c read) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a,
      ∀ (n : ℕ) (x : Record (Fin 8) n),
        (∀ j, |empirical x j - S.outcome P h β t j| < S.tolerance s c a ε) →
          ¬ miss read n t ε x := by
  filter_upwards [S.stability P hc hf (show 0 < ε/4 by positivity)]
    with h hh β hb t n x hx
  have h₁ := hh β hb t _ _ fun j => (hx j).le
  have h₂ : S.sensitivity s c a * S.tolerance s c a ε = ε/2 := by
    have hp := S.sensitivity_pos s a hc
    unfold Scan.tolerance
    field_simp
  unfold miss
  linarith only [he,h₁,h₂]

theorem Scan.loss_bound (hc : c ≠ 0) (hf : S.Nearest s c read) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a,
      ∀ n : ℕ, 0 < n → S.loss P read n h β t ε ≤
        1 / ((n:ℝ) * S.tolerance s c a ε ^ 2) := by
  filter_upwards [S.correct P hc hf he] with h hh β hb t n hn
  exact Trials.decoder (S.outcome_nonneg P h β t) (S.outcome_total P h β t)
    hn (S.tolerance_pos s a hc he) (hh β hb t n)

/-- The tolerance on the regulator does not depend on the number of trials
or confidence. The accuracy and the device have been fixed. -/
theorem Scan.confidence (hc : c ≠ 0) (hf : S.Nearest s c read) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a,
      ∀ q : ℝ, 0 < q → ∀ n : ℕ, 1 < q * n * S.tolerance s c a ε ^ 2 →
        S.loss P read n h β t ε < q := by
  filter_upwards [S.loss_bound P hc hf he] with h hh β hb t q hq n hn
  have hn' : 0 < n := Nat.pos_of_ne_zero (by intro e; norm_num [e] at hn)
  have ht := S.tolerance_pos s a hc he
  refine (hh β hb t n hn').trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
  rwa [← mul_assoc]

#print axioms Scan.tolerance_pos
#print axioms Scan.correct
#print axioms Scan.loss_bound
#print axioms Scan.confidence

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
