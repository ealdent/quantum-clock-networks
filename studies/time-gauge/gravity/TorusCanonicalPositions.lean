import TorusCanonicalScan

/-! # Four positions on a single common state -/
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

open Fock (embed ground)
variable (S : Scan p b)

def Scan.input : Fock.Space := Fock.source S.first.allowed S.second.allowed

theorem Scan.distinct : S.first.mode ≠ S.second.mode := by
  intro h
  have he := S.first.freq
  rw [h,S.second.freq] at he
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  rw [he] at hsq
  norm_num at hsq

theorem Scan.unit : ‖S.input‖ = 1 :=
  Fock.source_unit _ _ S.distinct

def Line.coupling {ν : ℝ} (L : Line p b ν) :=
  ADM.Slice.Tidal.signal p L.mode.1 L.mode.2 b

theorem Line.coupling_ne {ν : ℝ} (L : Line p b ν) : L.coupling ≠ 0 := L.seen

theorem Line.real_part {ν : ℝ} (L : Line p b ν) (y : X) (t : ℝ) :
    (packet p b t y L.mode).re =
      L.coupling * Real.cos (ν*t - angle L.mode.1 y) := by
  rw [packet,L.freq,Complex.mul_re,phase,Complex.exp_ofReal_mul_I_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]
  rfl

def Scan.mean (y : X) (t : ℝ) : ℝ :=
  (⟪S.input,Fock.Bounded.meter 2 p b t y S.input⟫_ℂ).re


theorem Scan.mean_eq (t q r : ℝ) :
    S.mean (S.position q r) t =
      (2/3) * (S.first.coupling * Real.cos (t - q) +
        S.second.coupling * Real.cos (√2*t - r)) := by
  rw [Scan.mean,Scan.input,Fock.source_response,S.first.real_part,S.second.real_part,
    one_mul,S.horizontal,S.vertical]

def Scan.site : Fin 4 → X :=
  ![S.position 0 0,S.position 0 π,S.position (π/2) (π/2),S.position (π/2) (-(π/2))]

theorem Scan.in_phase (t : ℝ) :
    S.mean (S.site 0) t = (2/3) * (S.first.coupling * Real.cos t +
      S.second.coupling * Real.cos (√2*t)) := by
  change S.mean (S.position 0 0) t = _
  rw [S.mean_eq,sub_zero,sub_zero]

theorem Scan.opposite (t : ℝ) :
    S.mean (S.site 1) t = (2/3) * (S.first.coupling * Real.cos t -
      S.second.coupling * Real.cos (√2*t)) := by
  change S.mean (S.position 0 π) t = _
  rw [S.mean_eq,sub_zero,Real.cos_sub_pi,mul_neg,sub_eq_add_neg]

theorem Scan.quarter (t : ℝ) :
    S.mean (S.site 2) t = (2/3) * (S.first.coupling * Real.sin t +
      S.second.coupling * Real.sin (√2*t)) := by
  change S.mean (S.position (π/2) (π/2)) t = _
  rw [S.mean_eq,Real.cos_sub_pi_div_two,Real.cos_sub_pi_div_two]

theorem Scan.split (t : ℝ) :
    S.mean (S.site 3) t = (2/3) * (S.first.coupling * Real.sin t -
      S.second.coupling * Real.sin (√2*t)) := by
  change S.mean (S.position (π/2) (-(π/2))) t = _
  rw [S.mean_eq,Real.cos_sub_pi_div_two,sub_neg_eq_add,Real.cos_add_pi_div_two,
    mul_neg,sub_eq_add_neg]

#print axioms Scan.distinct
#print axioms Scan.unit
#print axioms Line.coupling_ne
#print axioms Line.real_part
#print axioms Scan.mean_eq
#print axioms Scan.in_phase
#print axioms Scan.opposite
#print axioms Scan.quarter
#print axioms Scan.split

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
