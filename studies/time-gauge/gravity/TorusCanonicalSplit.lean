import TorusCanonicalActs
import TorusCanonicalRotation

/-! # Factorization of the de Sitter Bogoliubov matrix in traveling coordinates. -/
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


theorem rotor_form (r : ℝ) :
    rotor r = (Real.cos r:ℂ)-Real.sin r*Complex.I := by
  rw [rotor, show -Complex.I*(r:ℂ) = ((-r : ℝ):ℂ)*Complex.I by rw [Complex.ofReal_neg]; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring

/-- Removing the launch shear on the right makes the geometric evolution
exactly a free phase followed by the shear and scaling at the target. -/
theorem splitting (k t : ℝ) :
    alpha k t * sendA (1/k) 0 + beta k t * conj (sendB (1/k) 0) =
      sendA (1/k) t * rotor (waveAngle k t) ∧
    alpha k t * sendB (1/k) 0 + beta k t * conj (sendA (1/k) 0) =
      sendB (1/k) t * conj (rotor (waveAngle k t)) := by
  constructor
  all_goals
    simp only [alpha,beta,Pair.waveDen,Pair.waveNum,Pair.q,Pair.p,Pair.waveH,Pair.waveP,
      sendA,sendB,neg_zero,Real.exp_zero,Complex.ofReal_one,Complex.ofReal_div,rotor_form,
      map_add,map_mul,map_div₀,map_neg,map_sub,map_one,map_ofNat,Complex.conj_I,
      Complex.conj_ofReal]
    ring_nf
    simp only [Complex.I_sq]
    ring

#print axioms rotor_form
#print axioms splitting

end ADM.Quantum.Osgood.Quadratic.Canonical
