import SliceWeylWeight
import SliceWeylFockBase

/-! # Polarization sums for physical tidal modes. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm)
open Scalar (omega sincTime)
open Projector
open Smear (Profile)
open LocalAction.Torus (chord)
open scoped InnerProduct Real
variable {δ t : ℝ} {x y : X} {p : Profile δ} {k : Momentum} {F : Momentum → ℂ}
set_option maxHeartbeats 1400000
open Quantum.LatticeTT (turn pol)
open scoped ComplexConjugate
set_option maxRecDepth 3000

/-- Component of conformal Weyl, including both magnetic and electric parts.
The common overall factor √ℏ/(2a) is restored after taking the commutator. -/
inductive Slot
  | E (i j : I)
  | B (i j : I)
open Slot

def strength (p : Profile δ) (k : Momentum) := Real.sqrt (weight p k / 2)

def amplitude (p : Profile δ) (k : Momentum) (d : Fin 2) : Slot → ℝ
  | E i j => strength p k * pol k d i j
  | B i j => strength p k * (turn k (pol k d) i j / omega k)

def pair (p : Profile δ) (u v : Slot) (k : Momentum) :=
  ∑ d, amplitude p k d u * amplitude p k d v

theorem pair_comm (p : Profile δ) (u v : Slot) (k : Momentum) :
    pair p u v k = pair p v u k := by
  simp only [pair,mul_comm]

theorem strength_sq (p : Profile δ) (k : Momentum) :
    strength p k ^ 2 = weight p k / 2 := Real.sq_sqrt (div_nonneg (weight_nonneg p k) zero_le_two)

theorem pair_zero (p : Profile δ) (u v : Slot) : pair p u v 0 = 0 := by
  cases u <;> cases v <;> simp [pair,amplitude,strength,weight]

theorem pair_EE (p : Profile δ) (i j m n : I) (k : Momentum) :
    pair p (E i j) (E m n) k = weight p k * piTT (wave k) i j m n := by
  by_cases h : k = 0
  · simp [h,pair_zero,weight]
  have r := lattice_sum h i j m n
  unfold pair
  simp only [amplitude,mul_mul_mul_comm (strength p k) _ (strength p k),
    ← pow_two,← Finset.mul_sum,strength_sq]
  rw [show piTT (wave k) i j m n = _ from r.symm]
  ring

theorem pair_BB (p : Profile δ) (i j m n : I) (k : Momentum) :
    pair p (B i j) (B m n) k = pair p (E i j) (E m n) k := by
  by_cases h : k = 0
  · rw [h,pair_zero,pair_zero]
  have hw := (energy_pos h).ne'
  have r : (∑ d, turn k (pol k d) i j * turn k (pol k d) m n)/2 =
      Projector.sq (wave k) * piTT (wave k) i j m n := lattice_double_sum h i j m n
  rw [← norm_sq] at r
  rw [pair_EE]
  unfold pair
  simp only [amplitude,mul_mul_mul_comm (strength p k) _ (strength p k), div_mul_div_comm,
    ← pow_two,← Finset.mul_sum,← Finset.sum_div,strength_sq]
  rw [show (∑ d, turn k (pol k d) i j * turn k (pol k d) m n) =
    2 * (omega k ^ 2 * piTT (wave k) i j m n) by linarith only [r]]
  field_simp
theorem pair_BE (p : Profile δ) (i j m n : I) (k : Momentum) :
    pair p (B i j) (E m n) k = cubic (wave k) i j m n * area p k := by
  by_cases h : k = 0
  · rw [h,pair_zero,← cubic_eq,← norm_sq,Scalar.omega_zero]
    ring
  have hw := (energy_pos h).ne'
  have r : (∑ d, turn k (pol k d) i j * pol k d m n)/2 =
      curlPi (wave k) i j m n := lattice_curl_sum h i j m n
  rw [← cubic_eq,← norm_sq,← r]
  unfold pair
  simp only [amplitude,mul_mul_mul_comm (strength p k) _ (strength p k), div_mul_eq_mul_div,
    ← pow_two,← Finset.mul_sum,← Finset.sum_div,strength_sq,weight]
  field_simp

theorem EE_polynomial (p : Profile δ) (i j m n : I) (k : Momentum) :
    pair p (E i j) (E m n) k = quartic (wave k) i j m n * area p k / omega k := by
  rw [pair_EE,← quartic_eq,← norm_sq,weight]
  by_cases h : omega k = 0
  · simp [h]
  field_simp

#print axioms pair_comm
#print axioms strength_sq
#print axioms pair_zero
#print axioms pair_EE
#print axioms pair_BB
#print axioms pair_BE
#print axioms EE_polynomial

end Tidal

end ADM.Slice
