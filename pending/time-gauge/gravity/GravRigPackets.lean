import GravRigChart

/-! # Actual polynomial packets are absolutely integrable history tests -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rig
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae weight amp amp_pos law_integrable law_integral)
open Conditional
open Gowdy.History
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2360

open HalfFock.Dilation (basis raw)
open GravStationary (Bivariate)

private theorem integrable_basis (n : ℕ) : Integrable (basis 1 n) := by
  have h : IntegrableOn (fun t : ℝ => t ^ ((n:ℝ)-1/2) * Real.exp (-(1/2)*t)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s:=((n:ℝ)-1/2))
        (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (le_refl 1)
        (by norm_num : (0:ℝ)<1/2)
  refine ((HalfFock.Dilation.exp_integrable _).mp h).congr ?_
  filter_upwards with x
  rw [smul_eq_mul,← Real.exp_mul,basis,amp,← Real.exp_nat_mul]
  simp only [← Real.exp_add]
  congr 1
  ring

theorem integrable_raw (p : ℂ[X]) : Integrable (raw p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show raw (p+q) = raw p + raw q from funext (HalfFock.Dilation.raw_add p q)]
    exact hp.add hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,C_mul']
    rw [show raw (c • (X^n : ℂ[X])) = c • raw (X^n) from
      funext (HalfFock.Dilation.raw_smul _ _)]
    apply Integrable.smul
    · refine (integrable_basis n).mono' (HalfFock.Dilation.raw_continuous _).aestronglyMeasurable ?_
      filter_upwards with x
      rw [HalfFock.Dilation.raw_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (HalfFock.Dilation.basis_pos _ _ _)]

theorem tensor_mem (p : ℂ[X]) (y : Weighted) : chart (tensor (WJ p) y) ∈ Domain := by
  apply (test_iff _).mpr
  exact ((integrable_raw p).smul_const y).congr (chart_tensor p y).symm

theorem J_mem (p : Bivariate) : chart (J p) ∈ Domain := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add]
    exact Domain.add_mem hp hq
  | monomial n f =>
    rw [J_monomial]
    exact tensor_mem _ _

def polynomial : Bivariate →ₗ[ℂ] Domain :=
  (chart.toLinearEquiv.toLinearMap.comp J).codRestrict Domain J_mem

theorem polynomial_val (p : Bivariate) : (polynomial p).val = chart (J p) := rfl

variable (u : Interaction) (r : Stationary.Critical u)

def test : GravStationary.Test u →ₗ[ℂ] Domain := polynomial.comp (GravStationary.universal u r)

theorem test_val (p : GravStationary.Test u) : (test u r p).val = chart (packet u r p) := rfl

theorem test_dense : DenseRange (fun p => (test u r p).val) :=
  chart.surjective.denseRange.comp (packet_dense u r) chart.continuous

theorem test_kernel : LinearMap.ker (test u r) = GravStationary.constraints u r := by
  ext p
  rw [← packet_kernel,LinearMap.mem_ker,LinearMap.mem_ker]
  rw [← Subtype.val_inj,test_val,Submodule.coe_zero,← map_zero chart,chart.injective.eq_iff]

#print axioms integrable_raw
#print axioms test_dense
#print axioms test_kernel
end ADM.Quantum.GravJoint.Rig
