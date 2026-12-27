import Formal.ClockQuadratureConservation

/-!
Evaluate the two-point interference directly from a density
matrix. Positivity supplies Hermiticity. Unused basis
states contribute no yes probability.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Quadrature
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness ClockTrials
open scoped ComplexConjugate
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {A : X → ℝ} {B : Y → ℝ} {ρ : Mat (X × Y)}
variable {i j : X × Y} {s t g a b ε : ℝ} {z : ℂ} {f : Bool}

def baseline (σ : Mat Z) (x y : Z) := ((σ x x).re + (σ y y).re)/2

theorem evaluate (σ : Mat Z) (v : Z → ℂ) :
    BinaryStates.probability (outer v) σ = (dot v (σ.mulVec v)).re := by
  rw [BinaryStates.probability,outer_matrix,Matrix.trace_mul_comm,ray,Matrix.mul_vecMulVec,
    Matrix.trace_vecMulVec,dotProduct_comm]
  rfl

theorem ket (σ : Mat Z) (x y u : Z) (c : ℂ) :
    σ.mulVec (superpose x y c) u = σ u x + c*σ u y := by
  rw [Matrix.mulVec,dotProduct,superpose]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,
    mul_left_comm (σ u _) c,← mul_sum]
  simp [Meter.ket]

theorem statistics {σ : Mat Z} (x y : Z) {c : ℂ} (d : ‖c‖ = 1)
    (h : σ y x = conj (σ x y)) :
    BinaryStates.probability (yes x y c) σ = baseline σ x y + (c*σ x y).re := by
  have b : conj c * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,d,one_pow,Complex.ofReal_one]
  rw [yes,evaluate,probe,Matrix.mulVec_smul,dot_scale_l,dot_scale_r,← mul_assoc,
    coefficient,bra,ket,ket,h,mul_add (conj c),← mul_assoc (conj c) c,b,one_mul,← map_mul]
  simp [baseline,Complex.mul_re,Complex.add_re]
  ring

end ClockNetwork.Quadrature
