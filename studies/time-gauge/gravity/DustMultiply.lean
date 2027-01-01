import DustBand
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Continuous multipliers and the self-adjoint energy operator

All operators here are bounded and act on the whole Hilbert space.
Multiplication is a contractive unital algebra representation.
-/

noncomputable section
namespace DustEnergy.Band
open MeasureTheory Filter
open scoped InnerProductSpace Polynomial

variable (B : Band)

private theorem mul_mem (a : C(B.Point, ℂ)) (f : B.Space) :
    MemLp (fun x => a x * f x) 2 B.μ :=
  (Lp.memLp f).of_le_mul (c := ‖a‖)
    (a.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _))

private def pointwise (a : C(B.Point, ℂ)) (f : B.Space) : B.Space :=
  (B.mul_mem a f).toLp _

private theorem pointwise_ae (a : C(B.Point, ℂ)) (f : B.Space) :
    ⇑(B.pointwise a f) =ᵐ[B.μ] fun x => a x * f x :=
  (B.mul_mem a f).coeFn_toLp

private def product (a : C(B.Point, ℂ)) : B.Space →ₗ[ℂ] B.Space where
  toFun := B.pointwise a
  map_add' f g := by
    apply Lp.ext
    filter_upwards [B.pointwise_ae a (f + g), Lp.coeFn_add f g,
      Lp.coeFn_add (B.pointwise a f) (B.pointwise a g),
      B.pointwise_ae a f, B.pointwise_ae a g] with x h i j l r
    simp only [h, i, j, l, r, Pi.add_apply, mul_add]
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [B.pointwise_ae a (z • f), Lp.coeFn_smul z f,
      Lp.coeFn_smul z (B.pointwise a f), B.pointwise_ae a f] with x h i j l
    simp only [h, i, j, l, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]

private theorem product_bound (a : C(B.Point, ℂ)) (f : B.Space) :
    ‖B.product a f‖ ≤ ‖a‖ * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [B.pointwise_ae a f] with x h
  change ‖B.pointwise a f x‖ ≤ _
  rw [h, norm_mul]
  exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _)

private def op (a : C(B.Point, ℂ)) : B.Space →L[ℂ] B.Space :=
  (B.product a).mkContinuous ‖a‖ (B.product_bound a)

private theorem op_ae (a : C(B.Point, ℂ)) (f : B.Space) :
    ⇑(B.op a f) =ᵐ[B.μ] fun x => a x * f x := B.pointwise_ae a f

def multiply : C(B.Point, ℂ) →ₐ[ℂ] (B.Space →L[ℂ] B.Space) where
  toFun := B.op
  map_one' := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    filter_upwards [B.op_ae 1 f] with x h
    simpa using h
  map_zero' := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    filter_upwards [B.op_ae 0 f, Lp.coeFn_zero ℂ 2 B.μ] with x h z
    change B.op 0 f x = (0 : B.Space) x
    rw [h, z, ContinuousMap.zero_apply, zero_mul]
    rfl
  map_add' a b := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    filter_upwards [B.op_ae (a+b) f, Lp.coeFn_add (B.op a f) (B.op b f),
      B.op_ae a f, B.op_ae b f] with x h i j k
    simp only [ContinuousLinearMap.add_apply, i, h, Pi.add_apply, j, k,
      ContinuousMap.add_apply, add_mul]
  map_mul' a b := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    filter_upwards [B.op_ae (a*b) f, B.op_ae a (B.op b f), B.op_ae b f] with x h i j
    simp only [ContinuousLinearMap.mul_apply, h, i, j, ContinuousMap.mul_apply, mul_assoc]
  commutes' z := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    filter_upwards [B.op_ae (algebraMap ℂ C(B.Point, ℂ) z) f, Lp.coeFn_smul z f] with x h i
    exact h.trans i.symm

theorem multiply_ae (a : C(B.Point, ℂ)) (f : B.Space) :
    ⇑(B.multiply a f) =ᵐ[B.μ] fun x => a x * f x := B.op_ae a f

theorem norm_multiply_le (a : C(B.Point, ℂ)) : ‖B.multiply a‖ ≤ ‖a‖ :=
  (B.multiply a).opNorm_le_bound (norm_nonneg _) (B.product_bound a)

theorem multiply_continuous : Continuous B.multiply :=
  (B.multiply.toLinearMap.mkContinuous 1 fun a => by
    rw [one_mul]
    exact B.norm_multiply_le a).continuous

theorem multiply_put (a f : C(B.Point, ℂ)) : B.multiply a (B.put f) = B.put (a*f) := by
  apply Lp.ext
  filter_upwards [B.multiply_ae a (B.put f), B.put_ae f, B.put_ae (a*f)] with x h i j
  rw [h, i, j, ContinuousMap.mul_apply]

/-- Multiplication by the real coordinate on the chosen negative interval. -/
def energy : B.Space →L[ℂ] B.Space := B.multiply B.coordinate

theorem energy_ae (f : B.Space) :
    ⇑(B.energy f) =ᵐ[B.μ] fun x => ((x : ℝ) : ℂ) * f x := B.multiply_ae _ f

theorem energy_selfAdjoint : IsSelfAdjoint B.energy := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  simp only [ContinuousLinearMap.coe_coe, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [B.energy_ae f, B.energy_ae g] with x h k
  rw [h,k]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem energy_bound : ‖B.energy‖ ≤ -B.lo := by
  refine (B.norm_multiply_le _).trans ((ContinuousMap.norm_le _
    (neg_nonneg.mpr (B.ordered.trans B.negative).le)).mpr ?_)
  intro x
  rw [coordinate_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (x.property.2.trans_lt B.negative)]
  exact neg_le_neg x.property.1

theorem energy_realize (p : ℂ[X]) :
    B.energy (B.realize p) = B.realize (Polynomial.X * p) := by
  change B.multiply B.coordinate (B.put (Polynomial.aeval B.coordinate p)) =
    B.put (Polynomial.aeval B.coordinate (Polynomial.X * p))
  rw [B.multiply_put, Polynomial.aeval_mul, Polynomial.aeval_X]

#print axioms multiply_ae
#print axioms norm_multiply_le
#print axioms multiply_continuous
#print axioms multiply_put
#print axioms energy_ae
#print axioms energy_selfAdjoint
#print axioms energy_bound
#print axioms energy_realize
end DustEnergy.Band
