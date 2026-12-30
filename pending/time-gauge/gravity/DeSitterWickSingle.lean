import DeSitterWickPower

/-! # Matrix elements of a real quadrature on every circular level -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)

open Weyl Operator
open Triad (Side)

def singleFactor (b : Side) (α : ℂ) (q up : Bool) (n : Level) : ℂ :=
  direction b q * signed up α * (root q up n:ℂ)

def single (b : Side) (α : ℂ) (n : Level) : H₂ :=
  ∑ q : Bool, ∑ up : Bool, singleFactor b α q up n • Circular.state (gain q up n)

theorem direction_coordinates (b : Side) (z : Weyl.Label) :
    ⟪b.mode,coherent z⟫_ℂ = (direction b false * (a₁ * pos z) +
      direction b true * (a₁ * neg z)) * ⟪vacuum₂,coherent z⟫_ℂ := by
  have e : (2:ℂ) * (Circular.a:ℂ)^2 = 1 := by exact_mod_cast Circular.a_sq
  cases b
  · rw [Side.mode,Triad.sine_coherent,pos,neg,Circular.first,Circular.second]
    simp only [direction,a₁]
    linear_combination -((Ladder.factor 1:ℂ) * fstZ z * ⟪vacuum₂,coherent z⟫_ℂ) * e
  · rw [Side.mode,Triad.cosine_coherent,pos,neg,Circular.first,Circular.second]
    simp only [direction,a₁,Bool.false_eq_true,if_false,if_true]
    linear_combination ((Ladder.factor 1:ℂ) * sndZ z * ⟪vacuum₂,coherent z⟫_ℂ) *
      ((2 * (Circular.a:ℂ)^2) * Complex.I_sq - e)

theorem circular_coordinates (n : Level) (z : Weyl.Label) :
    ⟪Circular.state n,coherent z⟫_ℂ =
      power n.1 (pos z) * power n.2 (neg z) * ⟪vacuum₂,coherent z⟫_ℂ := by
  rw [Circular.coefficient,pos,neg,power,power]
  ring

theorem single_up (b : Side) (d : ℂ) (q : Bool) (n : Level) :
    conj (Complex.I * singleFactor b (-Complex.I*d) q true n) =
      conj d * direction b (!q) * sqrtN (count q true n) := by
  rw [singleFactor,signed,if_pos rfl,← mul_assoc Complex.I,mul_left_comm Complex.I,
    show Complex.I * (-Complex.I * d) = d by rw [← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]]
  simp only [map_mul,direction_flip,Complex.conj_ofReal,sqrtN,root]
  ring

theorem single_down (b : Side) (d : ℂ) (q : Bool) (n : Level) :
    conj (Complex.I * singleFactor b (-Complex.I*d) q false n) =
      -d * direction b (!q) * sqrtN (count q false n) := by
  simp only [singleFactor,signed,Bool.false_eq_true,if_false,map_mul,map_neg,direction_flip,
    Complex.conj_I,Complex.conj_ofReal,starRingEnd_self_apply,sqrtN,root]
  linear_combination d * direction b (!q) * (√(count q false n:ℝ):ℂ) * Complex.I_sq

theorem single_inner (b : Side) (d : ℂ) (n : Level) (z : Weyl.Label) :
    ⟪Complex.I • single b (-Complex.I*d) n,coherent z⟫_ℂ =
    ((-(direction b true * d) * sqrtN n.1 * power (n.1-1) (pos z)) * power n.2 (neg z) +
     power n.1 (pos z) * (-(direction b false * d) * sqrtN n.2 * power (n.2-1) (neg z))) *
      ⟪vacuum₂,coherent z⟫_ℂ +
    (power n.1 (pos z) * power n.2 (neg z)) *
      ⟪d • b.mode,coherent z⟫_ℂ := by
  simp only [single,Fintype.sum_bool,smul_add,smul_smul,inner_add_left,inner_smul_left,
    single_up,single_down,circular_coordinates,direction_coordinates]
  simp only [count,gain,Bool.false_eq_true,if_false,if_true,Bool.not_true,Bool.not_false]
  linear_combination
    (conj d * direction b false * power n.2 (neg z) * ⟪vacuum₂,coherent z⟫_ℂ) *
      power_up n.1 (pos z) +
    (conj d * direction b true * power n.1 (pos z) * ⟪vacuum₂,coherent z⟫_ℂ) *
      power_up n.2 (neg z)

#print axioms direction_coordinates
#print axioms single_inner
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
