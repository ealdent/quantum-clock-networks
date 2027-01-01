import TorusCanonicalTrace

/-! # A stable inverse for every finite chart window -/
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

def ideal (s c t : ℝ) :=
  (phase (epoch s c t), phase (√2 * epoch s c t))

theorem ideal_gain (s : ℝ) (hc : c ≠ 0) (hr : |r| ≤ a) (ht : |t| ≤ a) :
    |t-r| ≤ amplification s c a * dist (ideal s c t) (ideal s c r) := by
  apply clock_error s hc hr ht
  · rw [phase_gap,← dist_eq_norm,Prod.dist_eq]
    exact le_max_left _ _
  rw [mul_sub,phase_gap,← dist_eq_norm,Prod.dist_eq]
  exact le_max_right _ _

theorem ideal_injective (s : ℝ) (hc : c ≠ 0) :
    Function.Injective (ideal s c) := by
  intro t r he
  have h := ideal_gain s hc (le_max_left |r| |t|) (le_max_right _ _)
  rw [he,dist_self,mul_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

theorem ideal_continuous (s : ℝ) (hc : c ≠ 0) : Continuous (ideal s c) := by
  have hη : Continuous (epoch s c) := by
    rw [show epoch s c = fun t => -1 / (hubble c * exp (s+t)) from
      funext (fun t => Weyl.eta_eq s t hc)]
    have hne := Weyl.rate_ne hc
    fun_prop (disch := intros; exact mul_ne_zero hne (Real.exp_pos _).ne')
  have hp : Continuous phase := by unfold phase; fun_prop
  exact (hp.comp hη).prodMk (hp.comp (continuous_const.mul hη))

/-- A decoder using only the two measured amplitudes and calibrated
background data. The minimizer need not be unique away from the curve. -/
theorem decoder_exists (s : ℝ) (hc : c ≠ 0) (ha : 0 ≤ a) :
    ∃ read : ℂ × ℂ → Reading a,
      ∀ z (t : Reading a), dist (ideal s c (read z)) z ≤ dist (ideal s c t) z := by
  have hm (z : ℂ × ℂ) : ∃ r : Reading a, ∀ t : Reading a,
      dist (ideal s c r) z ≤ dist (ideal s c t) z := by
    obtain ⟨r,hr,he⟩ := (isCompact_Icc (a := -a) (b := a)).exists_isMinOn
      ⟨0,neg_nonpos.mpr ha,ha⟩ (((ideal_continuous s hc).dist (continuous_const (y := z))).continuousOn)
    exact ⟨⟨r,abs_le.mpr hr⟩,fun t => he (abs_le.mp t.property)⟩
  exact Classical.axiomOfChoice hm

theorem inverse_error (s : ℝ) (hc : c ≠ 0)
    {r t : Reading a} {z : ℂ × ℂ} {e : ℝ}
    (hfit : dist (ideal s c r) z ≤ dist (ideal s c t) z + e) :
    |t.val-r.val| ≤ amplification s c a * (2 * dist (ideal s c t) z + e) := by
  refine (ideal_gain s hc r.property t.property).trans
    (mul_le_mul_of_nonneg_left ?_ (amplification_pos s a hc).le)
  refine (dist_triangle _ z _).trans ?_
  rw [dist_comm z]
  linarith only [hfit]

#print axioms ideal_gain
#print axioms ideal_injective
#print axioms ideal_continuous
#print axioms decoder_exists
#print axioms inverse_error

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
