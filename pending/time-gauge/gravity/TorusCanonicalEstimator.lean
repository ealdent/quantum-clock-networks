import TorusCanonicalOutcomes
import TorusCanonicalDecoder

/-! # Stable inverse from one finite distribution -/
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

def Scan.reconstruct (f : Fin 8 → ℝ) := S.combine (means p b f)

theorem Scan.reconstruct_bound {f : Fin 8 → ℝ} {h : ℝ} {β : ScaleTT.Frame}
    {t : Reading a} {d : ℝ}
    (hmodel : ∀ i, |S.actual P.measurement h β t i - S.mean (S.site i) (epoch s c t)| < ε)
    (hfreq : ∀ j, |f j - S.outcome P h β t j| ≤ d) :
    dist (ideal s c t) (S.reconstruct f) ≤ S.gain * (8 * rangeBound p b * d + ε) := by
  rw [dist_comm,ideal,← S.recover]
  apply S.combine_bound
  intro i
  have ht := means_bound p b hfreq i
  rw [S.outcome_means P] at ht
  exact (abs_sub_le _ _ _).trans (add_le_add ht (hmodel i).le)

def Scan.sensitivity (s c a : ℝ) := 16 * amplification s c a * S.gain * rangeBound p b

theorem Scan.sensitivity_pos (s a : ℝ) (hc : c ≠ 0) : 0 < S.sensitivity s c a :=
  mul_pos (mul_pos (mul_pos (by norm_num) (amplification_pos s a hc)) S.gain_pos)
    (range_pos p b)

abbrev Estimator (a : ℝ) := (Fin 8 → ℝ) → Reading a

def Scan.Nearest (s c : ℝ) (read : Estimator a) : Prop :=
  ∀ f (t : Reading a), dist (ideal s c (read f)) (S.reconstruct f) ≤
    dist (ideal s c t) (S.reconstruct f)

theorem Scan.nearest_exists (s : ℝ) (hc : c ≠ 0) (ha : 0 ≤ a) :
    ∃ read : Estimator a, S.Nearest s c read := by
  obtain ⟨read,hread⟩ := decoder_exists s hc ha
  exact ⟨fun f => read (S.reconstruct f),fun f => hread _⟩

theorem Scan.stability (hc : c ≠ 0) {read : Estimator a} (hf : S.Nearest s c read)
    (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a,
      ∀ f d, (∀ j, |f j - S.outcome P h β t j| ≤ d) →
        |t.val - (read f).val| ≤ S.sensitivity s c a * d + ε := by
  have ha := amplification_pos s a hc
  have hg := S.gain_pos
  let e := ε / (2 * amplification s c a * S.gain)
  have he' : 0 < e := by unfold e; positivity
  filter_upwards [S.actual_limit P.measurement hc he'] with h hh β hb t f d hfd
  have hx := inverse_error s hc (e := 0) (by simpa using hf f t :
    dist (ideal s c (read f)) (S.reconstruct f) ≤ dist (ideal s c t) (S.reconstruct f) + 0)
  have hy := S.reconstruct_bound P (hh β hb t) hfd
  have heq : 2 * amplification s c a * S.gain * e = ε := by unfold e; field_simp
  unfold Scan.sensitivity
  linarith only [hx,heq,mul_le_mul_of_nonneg_left hy ha.le]

#print axioms Scan.reconstruct_bound
#print axioms Scan.sensitivity_pos
#print axioms Scan.nearest_exists
#print axioms Scan.stability

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
