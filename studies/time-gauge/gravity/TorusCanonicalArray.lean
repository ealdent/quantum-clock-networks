import TorusCanonicalSingle
import TorusCanonicalTesting

/-! # A fixed array and decoder in any open patch -/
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

/-- A marked array and one fixed decoder. All five positions, the state
direction, the relative pulse scale and the decoding rule are independent
of the number of interventions and of h. -/
structure ArrayClock (p : Profile δ) (b : Slot) (s c a : ℝ) where
  scan : Scan p b
  site : Fin 5 → X
  strength : ℝ
  decode : (Fin 5 → ℝ) → Reading a
  gain : ℝ
  pos : 0 < strength
  good : 0 < gain
  fit : ∀ (t : Reading a) (v : Fin 5 → ℝ) (d : ℝ),
    (∀ i, |v i - Real.sin (strength * scan.mean (site i) (epoch s c t))| ≤ d) →
    |t.val - (decode v).val| ≤ gain * d

theorem array_exists (p : Profile δ) (b : Slot) (s : ℝ) (hc : c ≠ 0)
    (ha : 0 ≤ a) (hr : 0 < radius) :
    ∃ C : ArrayClock p b s c a, ∀ i, ‖C.site i‖ < radius := by
  obtain ⟨S,y,k,f,G,hk,hy,hg,_,hd⟩ := patch_bound p b s hc ha hr
  exact ⟨⟨S,y,k,f,G,hk,hg,hd⟩,hy⟩

variable (L : ArrayClock p b s c a)

def ArrayClock.expectation (t : Reading a) :=
  L.scan.tones L.site L.strength (epoch s c t)

def ArrayClock.display (x : Record Chip n) :=
  (L.decode (averages (empirical x))).val

def ArrayClock.bad (ε : ℝ) (t : Reading a) (x : Record Chip n) :=
  ε ≤ |t.val - L.display x|

def ArrayClock.margin (ε : ℝ) := ε / (20 * L.gain)

theorem ArrayClock.margin_pos (he : 0 < ε) : 0 < L.margin ε :=
  div_pos he (mul_pos (by norm_num) L.good)

theorem ArrayClock.accurate (he : 0 < ε) (t : Reading a) (x : Record Chip n)
    (hx : ∀ i, |empirical x i - idealProb (L.expectation t) i| < L.margin ε) :
    ¬ L.bad ε t x := by
  have hg := L.good
  have hh := L.fit t (averages (empirical x)) _
    (averages_stable (f := L.expectation t) (fun i => (hx i).le))
  have ht : L.gain * (10 * L.margin ε) = ε/2 := by unfold ArrayClock.margin; field_simp; norm_num
  rw [ht] at hh
  exact not_le.mpr (hh.trans_lt (half_lt_self he))

theorem ArrayClock.ideal_risk (he : 0 < ε) (t : Reading a) (hn : 0 < n) :
    risk (idealProb (L.expectation t)) (fun x : Record Chip n => L.bad ε t x) ≤
      1 / ((n:ℝ) * L.margin ε ^ 2) :=
  Trials.decoder (p := idealProb (L.expectation t)) (fun _ => sq_nonneg _)
    (amp_prob _) hn (L.margin_pos he) (L.accurate he t)

theorem ArrayClock.ideal_exponential (he : 0 < ε) (t : Reading a) (hn : 0 < n) :
    risk (idealProb (L.expectation t)) (fun x : Record Chip n => L.bad ε t x) ≤
      20 * Real.exp (-2 * (n:ℝ) * L.margin ε ^ 2) := by
  have h := Trials.hoeffding (p := idealProb (L.expectation t)) (fun _ => sq_nonneg _)
    (amp_prob _) hn (L.margin_pos he)
    (bad := fun x => L.bad ε t x) (L.accurate he t)
  simpa only [show (Fintype.card Chip:ℝ) = 10 by simp [Chip],show (2:ℝ)*10 = 20 by norm_num] using h

#print axioms array_exists
#print axioms ArrayClock.margin_pos
#print axioms ArrayClock.accurate
#print axioms ArrayClock.ideal_risk
#print axioms ArrayClock.ideal_exponential

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
