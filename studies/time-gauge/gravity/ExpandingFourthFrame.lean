import ExpandingFourthExpansion
import ExpandingAlgebra
import AntisymResult

/-! # The fourth-order correction preserves the exact brackets and the matter probe -/
noncomputable section
namespace ADM.Quantum.Response.Fourth
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "A₀" => Conformal.curvature
local notation "v₀" => region.calculus.value

set_option maxRecDepth 4096 in
theorem conjugate_density (t : ℝ) :
    conj t (mult density) = ex (-2/3*t) • mult density := by
  apply conjugate_mult
  intro z
  have e := finite_weight (4/3*t) (fixed z (Real.exp (-t) • phi z))
    (show Weight.Eigen density (-1/2) from density_weight)
  rw [ofLabel_eval,ofLabel_eval,metric_density z (Real.exp (-t) • phi z),
    show (-1/2:ℝ)*(4/3*t) = -2/3*t by ring] at e
  rw [path,e]

theorem phase_swap (t c a m : ℝ) (u : Interaction) (Λ : ℝ) (r : R) :
    damped4 t c a m u Λ r = phase a t (dressed t c a m u Λ r) := by
  have h : Twice (phaseNormal t c a u Λ r) :=
    Twice.tilted _ _ (Twice.tilted _ _ (Antisym.scaled_twice t u Λ r))
  exact tilt_comm _ _ h _ _

def frame4 (c a m : ℝ) (A : Op) : Op :=
  tilt (Complex.I * (a:ℂ)^3) density (frame c a m A)

theorem damped4_eq (t c a m : ℝ) (u : Interaction) (Λ : ℝ) (r : R) :
    damped4 t c a m u Λ r = ex t • conj t (frame4 c a m (Half.halfH u Λ r)) := by
  rw [phase_swap,dressed_eq,frame4,conjugate_tilt _ _ _ _ _ (conjugate_density t),
    phase,tilt_smul,waveNumber,Complex.ofReal_pow]

theorem frame4_HH (c a m : ℝ) (u : Interaction) (Λ : ℝ) (r s : R) :
    br (frame4 c a m (Half.halfH u Λ r)) (frame4 c a m (Half.halfH u Λ s)) =
      Complex.I • Calculus.D (Half.shiftBy metric.w r s) := by
  have e (r : R) : Twice (frame c a m (Half.halfH u Λ r)) :=
    Twice.tilted _ _ (Twice.tilted _ _ (Twice.tilted _ _ (normal_twice u Λ r)))
  exact tilt_preserves _ _ (e r) (e s) (frame_HH c a m u Λ r s) static_density

theorem damped4_HH (t c a m : ℝ) (u : Interaction) (Λ : ℝ) (r s : R) :
    br (damped4 t c a m u Λ r) (damped4 t c a m u Λ s) =
      ex (-4/3*t) • (Complex.I • Calculus.D (Half.shiftBy metric.w r s)) := by
  rw [damped4_eq,damped4_eq,left_smul,right_smul,← conj_br,frame4_HH,conj_smul,
    Antisym.shift_conj,smul_comm Complex.I (ex _),smul_smul (ex t) (ex t),
    smul_smul (ex t * ex t) (ex _),ex_add,ex_add,show t+t + -10/3*t = -4/3*t by ring]

theorem damped4_DH (t c a m : ℝ) (u : Interaction) (Λ : ℝ) (X : Vec R) (r : R) :
    br (D X) (damped4 t c a m u Λ r) =
      Complex.I • damped4 t c a m u Λ (HalfFock.transport X r) := by
  rw [phase_swap,phase_swap,phase,static_density.tilt_D,dressed_DH,tilt_smul]

open Antisym

theorem damped4_readout (t c a m : ℝ) (u : Interaction) (Λ : ℝ) (r s f n g : R) :
    calibrated (damped4 t c a m u Λ) r s f n g =
      ex (-4/3*t) • mult (metricProbe r s f (n*g)) := by
  have h : Antisym.Admissible (phaseNormal t c a u Λ) :=
    ((scaled_admissible t u Λ).dressed (waveNumber c (2*t)) metric.v).dressed
      (waveNumber a (2/3*t)) Conformal.curvature
  have h' := h.dressed (waveNumber (a^3) (-2/3*t)) density
  exact (h'.calibration (exponentH c m) square r s f n g).trans
    ((h.calibration _ _ r s f n g).trans (phase_readout t c a u Λ r s f n g))

theorem damped4_sample (t c a m : ℝ) (u : Interaction) (Λ : ℝ) (z : Q) (s f g : R) :
    sample (damped4 t c a m u Λ) t z s f g = sample (scaled t u Λ) t z s f g := by
  rw [sample,sample,damped4_readout,calibrated_eq]

theorem damped4_separates (t c a m t' c' a' m' : ℝ) (u u' : Interaction) (Λ Λ' : ℝ)
    (z y : Q) :
    (∀ s f g, sample (damped4 t c a m u Λ) t z s f g =
      sample (damped4 t' c' a' m' u' Λ') t' y s f g) ↔ (g z).q = (g y).q := by
  simp only [damped4_sample]
  exact sample_iff t t' u u' Λ Λ' z y

#print axioms conjugate_density
#print axioms phase_swap
#print axioms damped4_eq
#print axioms frame4_HH
#print axioms damped4_HH
#print axioms damped4_DH
#print axioms damped4_readout
#print axioms damped4_separates

end ADM.Quantum.Response.Fourth
