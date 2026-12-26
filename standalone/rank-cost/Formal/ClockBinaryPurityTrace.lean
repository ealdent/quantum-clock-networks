import Formal.ClockBinaryStatesClock

/-!
Purity is the mean squared overlap of two independent draws.
A single orthogonal pair with positive conditional weight
suffices to make it strictly smaller than one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryPurity
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Challenge Storage Selection
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {H P : Operator X} {n : ℕ}
variable (L : Fin n → Link H P)

def purity (R : Mat X) := (R*R).trace.re

theorem reversed (u v : X → ℂ) : dot v u = conj (dot u v) := by
  simp only [dot,map_sum,map_mul,starRingEnd_apply,star_star]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem trace_product (u v : X → ℂ) :
    (ray u * ray v).trace = (Complex.normSq (dot u v):ℂ) := by
  rw [ray,ray,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_vecMulVec,
    dotProduct_comm,smul_dotProduct]
  change dot u v * dot v u = _
  rw [reversed u v,Complex.mul_conj]

theorem ray_purity (u : X → ℂ) (q : weight u = 1) : purity (ray u) = 1 := by
  simp [purity,trace_product,dot_self,q]

theorem expansion (b : Bool) :
    purity (pooled L b) = ∑ i, ∑ j, given L b i * given L b j *
      Complex.normSq (dot (vector L j) (vector L i)) := by
  simp only [purity,BinaryStates.pooled,Matrix.sum_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,trace_product,
    Complex.re_sum,Complex.real_smul,Complex.re_ofReal_mul,Complex.ofReal_re,mul_assoc,mul_sum]

end ClockNetwork.BinaryPurity
