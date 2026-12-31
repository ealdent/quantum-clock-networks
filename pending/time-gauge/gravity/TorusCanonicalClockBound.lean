import TorusCanonicalUnwrap
import TorusCanonicalWitness

/-! # Clock error from two phase discrepancies -/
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

theorem exp_gap (ha : |r| ≤ a) (hb : |t| ≤ a) :
    |t-r| ≤ exp a * |exp (-r) - exp (-t)| := by
  have h {x y : ℝ} (hy : |y| ≤ a) (hxy : x ≤ y) :
      |y-x| ≤ exp a * |exp (-x) - exp (-y)| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hxy),abs_of_nonneg
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hxy)))]
    have hu := Real.add_one_le_exp (y - x)
    rw [sub_eq_add_neg,Real.exp_add] at hu
    refine le_trans (b := exp y * (exp (-x) - exp (-y))) ?_
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans hy))
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hxy))))
    rw [mul_sub,←Real.exp_add y (-y),add_neg_cancel,Real.exp_zero]
    linarith only [hu]
  rcases le_total r t with ht|hr
  · exact h hb ht
  rw [abs_sub_comm t,abs_sub_comm (exp (-r))]
  exact h ha hr

def speed (s c : ℝ) := (-4/c)*exp (-s)

theorem speed_ne (s : ℝ) (hc : c ≠ 0) : speed s c ≠ 0 :=
  mul_ne_zero (div_ne_zero (by norm_num) hc) (Real.exp_pos _).ne'

theorem gap_eq (s r t : ℝ) (hc : c ≠ 0) :
    epoch s c t - epoch s c r = speed s c * (exp (-r) - exp (-t)) := by
  rw [←epoch_gap s r t hc,elapsed,elapsed,speed]
  ring

def turns (s c a : ℝ) := |speed s c| * (exp a + exp a) / π

theorem turn_max (s : ℝ) (hc : c ≠ 0) (hr : |r| ≤ a) (ht : |t| ≤ a) :
    |(epoch s c t - epoch s c r)/π| ≤ turns s c a := by
  rw [abs_div,abs_of_pos Real.pi_pos,gap_eq _ _ _ hc,abs_mul]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans hr)
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((neg_le_abs _).trans ht)

def amplification (s c a : ℝ) :=
  exp a * π * (1 + turns s c a * (4*turns s c a + 1)) / |speed s c|

theorem amplification_pos (s a : ℝ) (hc : c ≠ 0) : 0 < amplification s c a := by
  have hne := speed_ne s hc
  unfold amplification turns
  positivity

/-- Uniform inverse estimate on the entire log-scale window. -/
theorem clock_error (s : ℝ) (hc : c ≠ 0) (hr : |r| ≤ a) (ht : |t| ≤ a)
    (h₁ : ‖phase (epoch s c t - epoch s c r) - 1‖ ≤ d)
    (h₂ : ‖phase (√2 * (epoch s c t - epoch s c r)) - 1‖ ≤ d) :
    |t-r| ≤ amplification s c a * d := by
  have h := phase_error (turn_max s hc hr ht)
    (d := d) (by rw [div_mul_cancel₀ _ Real.pi_ne_zero]; exact h₁)
    (by rw [mul_assoc,div_mul_cancel₀ _ Real.pi_ne_zero]; exact h₂)
  rw [abs_div,abs_of_pos Real.pi_pos,div_le_iff₀ Real.pi_pos,
    gap_eq _ _ _ hc,abs_mul] at h
  rw [amplification,div_mul_eq_mul_div,le_div_iff₀ (abs_pos.mpr (speed_ne s hc))]
  exact (mul_le_mul_of_nonneg_right (exp_gap hr ht) (abs_nonneg _)).trans <| by
    rw [mul_comm (exp a),mul_assoc,mul_comm (exp a),←mul_assoc,
      mul_comm |exp (-r) - exp (-t)|]
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
    ring

#print axioms exp_gap
#print axioms speed_ne
#print axioms gap_eq
#print axioms turn_max
#print axioms amplification_pos
#print axioms clock_error

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
