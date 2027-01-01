import TorusCanonicalBeam
import TorusCanonicalKick
import TorusCanonicalCascade

/-! # Finite instruments that sample the imaginary part of each pulse -/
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

abbrev Chip := Fin 5 × Fin 2

def normal : ℂ := (Real.sqrt 20 : ℂ)⁻¹

theorem normal_sq : conj normal * normal = (20:ℂ)⁻¹ := by
  rw [normal,map_inv₀,Complex.conj_ofReal,← mul_inv,← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem normal_le : ‖normal‖ ≤ 1 := by
  rw [normal,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))

def tilt (j : Fin 2) := if j = 0 then -Complex.I else Complex.I

theorem tilt_norm (j : Fin 2) : ‖tilt j‖ = 1 := by fin_cases j <;> simp [tilt]

def sampler (B : Fin 5 → End) (x : Chip) : End :=
  normal • (1 + tilt x.2 • B x.1)


private theorem sc_mul (z : ℂ) (T K : End) : (z • T) * K = z • (T*K) := rfl
private theorem mul_sc (z : ℂ) (T K : End) : T * (z • K) = z • (T*K) := by
  ext x : 1
  exact map_smul T z (K x)

theorem tilt_unit {T : End} (ht : T ∈ unitary End) :
    star (Complex.I • T) * (Complex.I • T) = 1 := by
  rw [star_smul,Complex.star_def,Complex.conj_I,sc_mul,mul_sc,ht.1,
    smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

theorem binary_sum {T : End} (ht : star T * T = 1) :
    star (1-T) * (1-T) + star (1+T) * (1+T) = (4:ℂ) • (1:End) := by
  rw [star_sub (1:End) T,star_add (1:End) T,star_one,sub_mul,add_mul,mul_sub,mul_sub,mul_add,mul_add,
    ht,one_mul,one_mul,mul_one]
  rw [show (4:ℂ) = 1+1+1+1 by norm_num]
  simp only [add_smul (_ : ℂ) _ (1 : End),one_smul]
  abel

theorem sampler_pair (hB : ∀ i, B i ∈ unitary End) (i : Fin 5) :
    ∑ j, star (sampler B (i,j)) * sampler B (i,j) = ((5:ℂ)⁻¹) • (1:End) := by
  simp only [Fin.sum_univ_two,sampler,star_smul,sc_mul,mul_sc,smul_smul]
  simp only [Complex.star_def,mul_comm normal (conj normal),normal_sq,tilt,one_ne_zero,↓reduceIte,
    neg_smul Complex.I (B i),← sub_eq_add_neg (1:End) (Complex.I • B i)]
  rw [← smul_add ((20:ℂ)⁻¹) (_ : End) (_ : End),binary_sum (tilt_unit (hB i)),smul_smul]
  norm_num

theorem sampler_full (hB : ∀ i, B i ∈ unitary End) :
    ∑ x, star (sampler B x) * sampler B x = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sampler_pair hB]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul]
  norm_num

#print axioms normal_sq
#print axioms normal_le
#print axioms tilt_norm
#print axioms tilt_unit
#print axioms binary_sum
#print axioms sampler_pair
#print axioms sampler_full

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
