import TorusCanonicalAccuracy
import TorusAtlasSolve
import SliceWeylSix
import SliceWeylSmear

/-! # A statistical clock in the reduced quantization of a vacuum torus -/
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

variable {read : Estimator a}

theorem Scan.consistent (hc : c ≠ 0) (hf : S.Nearest s c read) (he : 0 < ε)
    {q : ℝ} (hq : 0 < q) :
    ∀ᶠ z : ℝ × ℕ in (𝓝[>] (0:ℝ)) ×ˢ atTop, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : Reading a, S.loss P read z.2 z.1 β t ε < q := by
  have hd := S.tolerance_pos s a hc he
  have hN : ∀ᶠ n : ℕ in atTop, 1 < q * n * S.tolerance s c a ε ^ 2 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (1 / (q * S.tolerance s c a ε ^ 2)))] with n hn
    simpa only [mul_assoc,mul_left_comm,mul_comm] using
      (div_lt_iff₀ (by positivity : 0 < q * S.tolerance s c a ε ^ 2)).mp hn
  filter_upwards [tendsto_fst.eventually (S.confidence P hc hf he),
    tendsto_snd.eventually hN] with z hh hz β hb t
  exact hh β hb t q hq z.2 hz

def Reliable (read : Estimator a) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ q : ℝ, 0 < q →
    ∀ᶠ z : ℝ × ℕ in (𝓝[>] (0:ℝ)) ×ˢ atTop, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : Reading a, S.loss P read z.2 z.1 β t ε < q

/-- Quantifiers in construction order. No detector, reserve, matched width
or successful readout is supplied as a hypothesis. -/
theorem clock_exists (s : ℝ) (hc : c ≠ 0) (ρ : TorusQuantum.Width) (p : Profile δ)
    (b : Slot) (cost : ℕ → ℝ) :
    ∃ (u : Atlas s c) (a : ℝ) (w : Window u a) (D : Layout Fock.six)
      (P : Apparatus ρ w D) (S : Scan p b) (read : Estimator a),
      0 < a ∧ Pair.Matched s (Pair.frame s) ∧
      Tendsto (fun h => h * cost (P.level h)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      (∀ h, IsPOVM (S.effects P h)) ∧ ‖S.input‖ = 1 ∧
      (∀ h β t, ∑ j, S.outcome P h β t j = 1) ∧
      S.Nearest s c read ∧ Reliable P S read := by
  obtain ⟨u⟩ := TorusAtlas.atlas_exists s hc
  obtain ⟨a,w⟩ := TorusAtlas.Clip.window_exists u
  obtain ⟨D⟩ := layout_exists Fock.six
  obtain ⟨P,hP⟩ := apparatus_exists ρ w D cost
  obtain ⟨S⟩ := scan_exists p b
  obtain ⟨f,hf⟩ := S.nearest_exists s hc w.pos.le
  exact ⟨u,a,w,D,P,S,f,w.pos,fun _ => rfl,hP,S.povm P,S.unit,
    S.outcome_total P,hf,fun _ he _ hq => S.consistent P hc hf he hq⟩

#print axioms Scan.consistent
#print axioms clock_exists

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
