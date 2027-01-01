import TorusCanonicalSampler

/-! # The ideal observable distribution and its inversion -/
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

open Pair.Sample (ev IsPOVM)
open Trials (Record empirical risk weight)
open scoped BigOperators
variable {A : Finset Site} {ρ w J} {D : Layout J} (P : Apparatus ρ w D)
variable (S : Scan p b) {B : Fin 5 → End} {n : ℕ}

def amplitude (f : Fin 5 → ℝ) (x : Chip) : ℂ :=
  normal * (1 + tilt x.2 * phase (f x.1))

def idealProb (f : Fin 5 → ℝ) (x : Chip) := ‖amplitude f x‖^2

def averages (v : Chip → ℝ) (i : Fin 5) := 5 * (v (i,0) - v (i,1))

theorem amp_normal : ‖normal‖^2 = (20:ℝ)⁻¹ := by
  rw [normal,norm_inv,inv_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by norm_num)]

theorem amp_value (f : Fin 5 → ℝ) (i : Fin 5) (j : Fin 2) :
    idealProb f (i,j) = (1 + (if j = 0 then 1 else -1) * Real.sin (f i))/10 := by
  change ‖normal * (1 + tilt j * phase (f i))‖^2 = _
  rw [norm_mul,mul_pow,amp_normal,norm_add_sq (𝕜:=ℂ),norm_one,
    norm_mul,tilt_norm,phase_norm]
  fin_cases j <;> simp [tilt,phase,Complex.exp_ofReal_mul_I_im] <;> ring

theorem amp_prob (f : Fin 5 → ℝ) : ∑ x, ‖amplitude f x‖^2 = 1 := by
  have h (i : Fin 5) : ∑ j, idealProb f (i,j) = 1/5 := by
    rw [Fin.sum_univ_two,amp_value,amp_value]
    norm_num
    ring
  change ∑ x, idealProb f x = 1
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  norm_num

theorem averages_exact (f : Fin 5 → ℝ) (i : Fin 5) :
    averages (idealProb f) i = Real.sin (f i) := by
  rw [averages,amp_value,amp_value]
  norm_num
  ring

theorem averages_stable {v : Chip → ℝ} {f : Fin 5 → ℝ}
    (h : ∀ j, |v j - idealProb f j| ≤ ε) (i : Fin 5) :
    |averages v i - Real.sin (f i)| ≤ 10 * ε := by
  rw [← averages_exact,averages,averages,← mul_sub,sub_sub_sub_comm,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (h _) (h _)))
    (by norm_num : (0:ℝ)≤5)).trans ?_
  exact le_of_eq (by ring)

#print axioms amp_normal
#print axioms amp_value
#print axioms amp_prob
#print axioms averages_exact
#print axioms averages_stable

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
