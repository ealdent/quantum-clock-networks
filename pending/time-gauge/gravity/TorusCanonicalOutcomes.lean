import TorusCanonicalScanPOVM

/-! # A single physical distribution reads all four real quadratures -/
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

def Scan.outcome (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (j : Fin 8) : ℝ :=
  ev (P.launched h β t (Measurement.align s c S.input)) (S.effects P h j)

theorem Scan.outcome_nonneg (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (j : Fin 8) :
    0 ≤ S.outcome P h β t j := (S.povm P h).positive j _

theorem Scan.outcome_total (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) :
    ∑ j, S.outcome P h β t j = 1 := by
  unfold Scan.outcome
  rw [← map_sum,(S.povm P h).total,Pair.Sample.ev_one,Apparatus.launched_norm,
      LinearIsometry.norm_map,S.unit,one_pow]

def means (p : Profile δ) (b : Slot) (f : Fin 8 → ℝ) (i : Fin 4) :=
  4 * rangeBound p b * (f (label (i,0)) - f (label (i,1)))

theorem ev_push (W : Physical) (x : ↥neutral) (B : End) :
    ev (W x) B = ev x (observe W B) := by
  rw [Pair.Sample.ev_eq,Pair.Sample.ev_eq,observe_apply,← W.inner_map_map x,
    LinearIsometryEquiv.apply_symm_apply]

theorem Scan.outcome_means (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) :
    means p b (S.outcome P h β t) = S.actual P.measurement h β t := by
  ext i
  unfold means Scan.outcome Scan.effects
  rw [frequency_difference,Scan.operator,← Complex.ofReal_inv,ev_real,
    Apparatus.launched,ev_push]
  have hpos := range_pos p b
  change 4 * rangeBound p b * ((rangeBound p b)⁻¹ * S.actual P.measurement h β t i / 4) =
    S.actual P.measurement h β t i
  field_simp

theorem means_bound {f g : Fin 8 → ℝ} (p : Profile δ) (b : Slot)
    (h : ∀ j, |f j - g j| ≤ ε) (i : Fin 4) :
    |means p b f i - means p b g i| ≤ 8 * rangeBound p b * ε := by
  unfold means
  rw [← mul_sub,sub_sub_sub_comm,abs_mul,abs_of_pos (mul_pos (by norm_num) (range_pos p b))]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (h _) (h _)))
    (mul_pos (by norm_num) (range_pos p b)).le).trans ?_
  exact le_of_eq (by ring)

#print axioms Scan.outcome_nonneg
#print axioms Scan.outcome_total
#print axioms ev_push
#print axioms Scan.outcome_means
#print axioms means_bound

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
