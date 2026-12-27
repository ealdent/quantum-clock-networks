import Formal.ClockQuadratureEntanglement

/-!
Separable coherence between two corners requires
population on the crossed corners. This is a direct
product proof of the arithmetic mean bound.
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
open Real
variable {w : Fin 5 → ℝ} {x y : ℝ}
variable {E : ℝ} {K : Type} [Fintype K]

def swapAt (i j : X × Y) : X × Y := (i.1,j.2)

omit [Fintype X] [Fintype Y] in
theorem single (a : X → ℂ) (b : Y → ℂ) (i j : X × Y) :
    2*‖ray (Apparatus.product a b) i j‖ ≤
      (ray (Apparatus.product a b) (swapAt i j) (swapAt i j)).re +
      (ray (Apparatus.product a b) (swapAt j i) (swapAt j i)).re := by
  have c (x : X × Y) : (ray (Apparatus.product a b) x x).re =
      ‖Apparatus.product a b x‖^2 := by
    change (Apparatus.product a b x * conj (Apparatus.product a b x)).re = _
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [c,c]
  simp only [ray,Matrix.vecMulVec_apply,Pi.star_apply,norm_mul,norm_star,swapAt,
    Apparatus.product]
  nlinarith only [sq_nonneg (‖a i.1‖ * ‖b j.2‖ - ‖a j.1‖ * ‖b i.2‖)]

theorem cross (h : EnergyShell.Separable ρ) (i j : X × Y) :
    2 * ‖ρ i j‖ ≤ (ρ (swapAt i j) (swapAt i j)).re + (ρ (swapAt j i) (swapAt j i)).re := by
  obtain ⟨J,_,w,a,b,p,_,_,_,rfl⟩ := h
  simp only [EnergyShell.ensemble,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
    Complex.re_sum,Complex.re_ofReal_mul]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p k),← mul_add,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (single _ _ i j) (p k)

end ClockNetwork.Quadrature
