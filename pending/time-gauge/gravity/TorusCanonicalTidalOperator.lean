import TorusCanonicalTidalInstall

/-! Transport of the physical canonical variables on the full number domain. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
open scoped Real ComplexConjugate
open ADM.Slice.Tidal
open HJ.Flow
open LatticeCharge (Site idx)
open Pair (width gain Matched)
open Real (exp)
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 3300
set_option synthInstance.maxHeartbeats 300000

variable {s c t h ω : ℝ} {β : ScaleTT.Frame} {i : Site}
open AntiWick.Infinite (Space neutral)
open TorusSpace (Point)
open LatticeTT (freq pol turn)
open ADM.Slice.WaveSharp (angle)
variable {A : Finset Site} {x : Space} {δ : ℝ}

/-- Quantization of a linear functional on the initial free plane. -/
def linear (h : ℝ) (i : Site) (j : Fin 2) (a b : ℝ) (x : Space) : Space :=
  (a : ℂ) • canonicalQ h i j x + (b : ℂ) • canonicalP h i j x

theorem rotate_plane (θ : Site → ℝ) (h : ℝ) (i : Site) (j : Fin 2)
    (hx : regular x) :
    canonicalQ h i j (rotate θ x) =
      rotate θ (linear h i j (Real.cos (θ i)) (Real.sin (θ i)) x) ∧
    canonicalP h i j (rotate θ x) =
      rotate θ (linear h i j (-Real.sin (θ i)) (Real.cos (θ i)) x) := by
  have hr : Row (rotate θ) i (rotor (θ i)) 0 := rotate_row θ i
  simp only [linear,canonicalQ,canonicalP,lower_row hr j hx,raise_row hr j hx,
    map_zero,zero_smul,add_zero,← map_add,← map_sub,← map_smul,rotor_form,
    map_mul,map_sub (starRingEnd ℂ),Complex.conj_I,Complex.ofReal_neg,Complex.conj_ofReal]
  constructor
  · apply congrArg (rotate θ)
    module
  · apply congrArg (rotate θ)
    have twice (r : ℂ) (v : Space) : Complex.I • r • Complex.I • v = -(r • v) := by
      rw [smul_comm Complex.I r,smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul,smul_neg]
    simp only [sub_smul,smul_sub,mul_smul,neg_smul,smul_neg,twice]
    module

/-- Same normalization as the relative free flow, with absolute origin η = 0. -/
def angleAt (s c t : ℝ) (i : Site) :=
  siteFreq i * DeSitter.eta c (proper s c t)

def model (s c t : ℝ) (A : Finset Site) : Motion :=
  (rotate (angleAt s c t)).trans (meter s c A t)

theorem model_good (s c t : ℝ) (A : Finset Site) :
    Admissible (model s c t A) :=
  (rotate_admissible _).thenDo (meter_spec s c A t).good

theorem model_launch (s t : ℝ) (hc : c ≠ 0) (A : Finset Site) (x : Space) :
    model s c t A x =
      meter s c A t (rotate (wave s c t) (rotate (launchPhase s c) x)) := by
  have ha : angleAt s c t = wave s c t + launchPhase s c := funext (angle_from_launch s t hc)
  rw [model,LinearIsometryEquiv.trans_apply,ha,rotate_add]

#print axioms rotate_plane
#print axioms model_good
#print axioms model_launch
end ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
