import TorusUnitaryEvolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Differentiation at the source and the operator-valued Duhamel formula -/
noncomputable section
namespace ADM.Quantum.TorusUnitary
open Set Filter
open scoped Topology InnerProductSpace NNReal ComplexConjugate
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 800000

namespace Path
attribute [local instance] realE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open MeasureTheory
variable (A B : Path E) (κ s t : ℝ)

theorem generator_star : star (A.generator κ t) = -(A.generator κ t) := by
  have h : star (A.H t) = A.H t := A.hermitian t
  rw [generator,star_smul,h,Complex.star_def,map_mul,Complex.conj_neg_I,
    Complex.conj_ofReal,neg_mul,neg_smul,neg_neg]

theorem U_star : star (A.U κ s t) = A.U κ t s := A.U_adjoint κ s t

theorem U_reverse_derivative :
    HasDerivAt (fun u => A.U κ u t) (-(A.U κ s t * A.generator κ s)) s := by
  have h := (starL' ℝ (A:=E →L[ℂ] E)).hasFDerivAt.comp_hasDerivAt s (A.U_derivative κ t s)
  change HasDerivAt (fun u => star (A.U κ t u)) (star (A.generator κ s * A.U κ t s)) s at h
  simpa only [U_star,star_mul,generator_star,mul_neg] using h

theorem U_reverse_continuous : Continuous (fun u => A.U κ u t) :=
  continuous_iff_continuousAt.mpr fun s => (A.U_reverse_derivative κ s t).continuousAt

theorem U_mul (u : ℝ) : A.U κ t u * A.U κ s t = A.U κ s u := by
  apply ContinuousLinearMap.ext
  exact A.U_cocycle κ s t u

theorem U_joint : Continuous (fun p : ℝ × ℝ => A.U κ p.1 p.2) := by
  have e : (fun p : ℝ × ℝ => A.U κ p.1 p.2) =
      fun p => A.U κ 0 p.2 * A.U κ p.1 0 := funext fun _ => (A.U_mul κ _ _ _).symm
  rw [e]
  exact ((A.U_continuous κ 0).comp continuous_snd).mul
    ((A.U_reverse_continuous κ 0).comp continuous_fst)

/-- Duhamel integrand with A acting on the initial state and B transporting
the inserted generator difference to the final time. -/
def insertion (r : ℝ) := B.U κ r t * (A.generator κ r - B.generator κ r) * A.U κ s r

theorem insertion_continuous : Continuous (A.insertion B κ s t) :=
  ((B.U_reverse_continuous κ t).mul
    ((A.generator_continuous κ).sub (B.generator_continuous κ))).mul (A.U_continuous κ s)

theorem mixed_derivative (r : ℝ) :
    HasDerivAt (fun u => B.U κ u t * A.U κ s u) (A.insertion B κ s t r) r := by
  have h := (B.U_reverse_derivative κ r t).mul (A.U_derivative κ s r)
  change HasDerivAt (fun u => B.U κ u t * A.U κ s u)
    (-(B.U κ r t * B.generator κ r) * A.U κ s r +
      B.U κ r t * (A.generator κ r * A.U κ s r)) r at h
  rw [neg_mul,add_comm,← sub_eq_add_neg,← mul_assoc,← sub_mul,← mul_sub] at h
  exact h

theorem duhamel :
    A.U κ s t - B.U κ s t = ∫ r in s..t, A.insertion B κ s t r := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun u => B.U κ u t * A.U κ s u) (f':=A.insertion B κ s t)
    (fun r _ => A.mixed_derivative B κ s t r)
    ((A.insertion_continuous B κ s t).intervalIntegrable s t)
  simpa only [U_self,one_mul,mul_one] using h.symm

#print axioms U_reverse_derivative
#print axioms U_joint
#print axioms duhamel

end Path
end ADM.Quantum.TorusUnitary
