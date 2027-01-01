import GravReading
import HalfDilationChart

/-! # The two physical labels in an iterated Hilbert space

The outer measure is on the scalar variance T. The inner one is a chosen
positive-support law on the gravitational label θ. In the algebraic
polynomial, the order is reversed since the coefficients are in ℂ[T].
-/
noncomputable section
namespace ADM.Quantum.GravJoint
open MeasureTheory Set Filter Polynomial GravStationary
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense poly_mem)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

abbrev Space := Lp Weighted 2 μ

/-- Evaluate each variance coefficient, leaving the polynomial in θ. -/
def slice (t : ℝ) : Bivariate →ₐ[ℂ] ℂ[X] := mapAlgHom (aeval (t:ℂ))

theorem slice_coeff (t : ℝ) (p : Bivariate) (n : ℕ) :
    (slice t p).coeff n = (p.coeff n).eval (t:ℂ) := by
  rw [slice,coe_mapAlgHom,coeff_map]
  rfl

theorem slice_monomial (t : ℝ) (n : ℕ) (f : ℂ[X]) :
    slice t (monomial n f) = f.eval (t:ℂ) • X^n := by
  rw [slice,coe_mapAlgHom,map_monomial,← C_mul_X_pow_eq_monomial,C_mul']
  rfl

theorem slice_eval (t w : ℝ) (p : Bivariate) :
    (slice t p).eval (w:ℂ) = (p.eval (C (w:ℂ))).eval (t:ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,eval_add,hp,hq,eval_add,eval_add]
  | monomial n f =>
    rw [slice_monomial,eval_smul,eval_pow,eval_X,at_monomial,eval_smul,smul_eq_mul,
      smul_eq_mul,mul_comm]

theorem slice_mem (p : Bivariate) :
    MemLp (fun t => WJ (slice t p)) 2 μ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n f =>
    simp only [slice_monomial,map_smul]
    exact (poly_mem f).continuousLinearMap_comp
      (ContinuousLinearMap.toSpanSingleton ℂ (WJ (X^n)))

private def assemble (p : Bivariate) : Space := (slice_mem p).toLp _

private theorem assemble_ae (p : Bivariate) :
    ⇑(assemble p) =ᵐ[μ] fun t => WJ (slice t p) := (slice_mem p).coeFn_toLp

def J : Bivariate →ₗ[ℂ] Space where
  toFun := assemble
  map_add' p q := by
    apply Lp.ext
    filter_upwards [assemble_ae (p+q),Lp.coeFn_add (assemble p) (assemble q),
      assemble_ae p,assemble_ae q] with t e h a b
    rw [e,h,Pi.add_apply,a,b,map_add,map_add]
  map_smul' c p := by
    apply Lp.ext
    filter_upwards [assemble_ae (c • p),Lp.coeFn_smul c (assemble p),assemble_ae p]
      with t e h a
    rw [RingHom.id_apply,e,h,Pi.smul_apply,a,map_smul,map_smul]

theorem J_ae (p : Bivariate) : ⇑(J p) =ᵐ[μ] fun t => WJ (slice t p) := assemble_ae p

theorem J_eval (p : Bivariate) :
    ∀ᵐ t ∂μ, ∀ᵐ w ∂μ, J p t w = (p.eval (C (w:ℂ))).eval (t:ℂ) := by
  filter_upwards [J_ae p] with t ht
  filter_upwards [WJ_ae (slice t p)] with w hw
  rw [ht,hw,slice_eval]

theorem J_inj : Function.Injective J := by
  intro p q h
  apply Polynomial.ext
  intro n
  apply WJ_inj
  apply Lp.ext
  filter_upwards [WJ_ae (p.coeff n),WJ_ae (q.coeff n),J_ae p,J_ae q] with t a b c d
  rw [a,b,← slice_coeff,← slice_coeff]
  rw [h,d] at c
  rw [WJ_inj c]

#print axioms slice_coeff
#print axioms slice_monomial
#print axioms slice_eval
#print axioms slice_mem
#print axioms J_ae
#print axioms J_eval
#print axioms J_inj
end ADM.Quantum.GravJoint
