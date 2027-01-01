import TorusSharpApprox
import TorusSharpLadder
import TorusSharpRotate

/-! # Real polynomial decoding on the oscillator -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory AntiWick
open scoped Real
variable {f : ℝ → ℝ} {a C : ℝ}

open Polynomial
variable {k : ℝ}

section Algebra
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem intertwine (V : F →ₗᵢ[ℂ] E) (A : E →L[ℂ] E) (B : F →L[ℂ] F)
    (h : ∀ x, A (V x) = V (B x)) (p : Polynomial ℝ) (v : F) :
    aeval A p (V v) = V (aeval B p v) := by
  induction p using Polynomial.induction_on generalizing v with
  | C r =>
    simp only [aeval_C,Algebra.algebraMap_eq_smul_one,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,← Complex.coe_smul, map_smul]
  | add p q hp hq => simp only [map_add, ContinuousLinearMap.add_apply,hp,hq]
  | monomial n r ih =>
    rw [pow_succ,← mul_assoc,map_mul (aeval A),map_mul (aeval B),aeval_X,aeval_X,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,h,ih]

theorem polynomial_self [CompleteSpace E] {A : E →L[ℂ] E}
    (hA : IsSelfAdjoint A) (p : Polynomial ℝ) :
    IsSelfAdjoint (aeval A p) := by
  induction p using Polynomial.induction_on with
  | C r =>
    rw [aeval_C]
    exact IsSelfAdjoint.algebraMap _ (show IsSelfAdjoint r from star_trivial _)
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n r _ =>
    rw [map_mul,aeval_C,map_pow,aeval_X,Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc,one_mul]
    exact IsSelfAdjoint.smul (show IsSelfAdjoint r from star_trivial _) (hA.pow _)

end Algebra

theorem transform_polynomial (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)
    (p : Polynomial ℝ) (v : Fock Unit) :
    ⇑(transform (aeval (quant hf hC) p v)) =ᵐ[volume] fun t =>
      Complex.ofReal (p.eval (smear f t)) * transform v t := by
  induction p using Polynomial.induction_on generalizing v with
  | C r =>
    rw [aeval_C,Algebra.algebraMap_eq_smul_one,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,← Complex.coe_smul,map_smul]
    simpa only [Pi.smul_apply,smul_eq_mul,eval_C] using
      Lp.coeFn_smul (r:ℂ) (transform v)
  | add p q hp hq =>
    rw [map_add,ContinuousLinearMap.add_apply,map_add]
    filter_upwards [Lp.coeFn_add (transform (aeval (quant hf hC) p v))
      (transform (aeval (quant hf hC) q v)),hp v,hq v] with t ht h₁ h₂
    simp only [ht,Pi.add_apply,h₁,h₂,eval_add,Complex.ofReal_add,add_mul]
  | monomial n r ih =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,ContinuousLinearMap.mul_apply]
    filter_upwards [ih (quant hf hC v),transform_quant_ae hf hC v] with t ht hu
    rw [eval_mul,eval_X,Complex.ofReal_mul,mul_assoc,ht,hu]

def oneMeter (ha : 0 < a) (k : ℝ) :=
  quant (meter_continuous a k) (meter_bound ha k)

theorem polynomial_number (ha : 0 < a) (hk : 0 < k) (m : ℕ) :
    Tendsto (fun n => aeval (oneMeter ha k) (polynomials ha hk n) (number m))
      atTop (𝓝 (ladder m)) := by
  apply transform.isometry.isEmbedding.tendsto_nhds_iff.mpr
  exact spectral_limit ha hk _ _ _ (transform_number m) (fun n =>
    transform_polynomial (meter_continuous a k) (meter_bound ha k)
      (polynomials ha hk n) (number m))

#print axioms intertwine
#print axioms polynomial_self
#print axioms transform_polynomial
#print axioms polynomial_number

end ADM.Quantum.Sharp
