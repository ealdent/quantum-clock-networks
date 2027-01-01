import TorusCanonicalPositions

/-! # Exact phase recovery and its sensitivity to real-valued errors -/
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

def recoverLine (g x y : ℝ) : ℂ :=
  ((3*x/(4*g):ℝ) : ℂ) + ((3*y/(4*g):ℝ) : ℂ)*Complex.I

theorem recover_exact {g : ℝ} (hg : g ≠ 0) (t : ℝ) :
    recoverLine g ((4/3) * (g * Real.cos t)) ((4/3) * (g * Real.sin t)) = phase t := by
  rw [recoverLine,show 3 * (4/3 * (g * Real.cos t)) / (4*g) = Real.cos t by field_simp,
    show 3 * (4/3 * (g * Real.sin t)) / (4*g) = Real.sin t by field_simp]
  rw [phase,Complex.exp_mul_I,Complex.ofReal_sin,Complex.ofReal_cos]

def Scan.combine (v : Fin 4 → ℝ) :=
  (recoverLine S.first.coupling (v 0 + v 1) (v 2 + v 3),
    recoverLine S.second.coupling (v 0 - v 1) (v 2 - v 3))

theorem Scan.recover (t : ℝ) :
    S.combine (fun i => S.mean (S.site i) t) = (phase t, phase (√2*t)) := by
  rw [Scan.combine,S.in_phase,S.opposite,S.quarter,S.split,
    ←recover_exact S.first.coupling_ne,←recover_exact S.second.coupling_ne]
  congr 2 <;> ring

theorem recover_le {g x y z w : ℝ} (hx : |x-z| ≤ 2*ε) (hy : |y-w| ≤ 2*ε) :
    dist (recoverLine g x y) (recoverLine g z w) ≤ (3/|g|) * ε := by
  have hr (x z : ℝ) (h : |x-z| ≤ 2*ε) :
      ‖((3*x/(4*g):ℝ):ℂ) - ((3*z/(4*g):ℝ):ℂ)‖ ≤ 3/(4*|g|) * (2*ε) := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,←sub_div,
      ← mul_sub,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),
      abs_of_pos (by norm_num : (0:ℝ)<4),mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [dist_eq_norm,recoverLine,recoverLine,add_sub_add_comm,←sub_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one]
  refine (add_le_add (hr _ _ hx) (hr _ _ hy)).trans_eq ?_
  ring

#print axioms recover_exact
#print axioms Scan.recover
#print axioms recover_le

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
