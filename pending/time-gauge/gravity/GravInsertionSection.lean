import GravInsertionWords
import GravInsertionAverage

/-! # Finite empirical sections of the complete stationary quotient -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
open Weight
open HalfFock (P)
open HalfFock.Variance (poly moment)
open HalfFock.Insertion (cost probeSum probeSum_poly diagonal diagonal_nonneg)
open HalfFock.Insertion (average average_poly average_square square_norm)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

variable (u : Interaction) (r : Critical u)

def empirical (n : ℕ) : Bivariate →ₗ[ℂ] Test u :=
  Polynomial.lsum fun j => (lift u j).comp ((Stationary.scalarSection u).comp (average n))

theorem empirical_monomial (n j : ℕ) (q : ℂ[X]) :
    empirical u n (monomial j q) =
      lift u j (Stationary.scalarSection u (average n q)) := by
  rw [empirical,Polynomial.lsum_apply,Polynomial.sum_monomial_index]
  · rfl
  exact map_zero _

theorem surface_empirical (n : ℕ) (p : Bivariate) (w : ℝ) :
    surface u r w (empirical u n p) = average n (p.eval (C (w:ℂ))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,eval_add,map_add]
  | monomial j q =>
    rw [empirical_monomial,surface_lift,Stationary.scalar_right,at_monomial,map_smul]

theorem surface_canonical (p : Bivariate) (w : ℝ) :
    surface u r w (canonical u p) = HalfFock.Moments.unitLift (p.eval (C (w:ℂ))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,eval_add,map_add]
  | monomial j q =>
    rw [canonical_monomial,surface_lift,Stationary.scalar_right,at_monomial,map_smul]

theorem empirical_section {n : ℕ} (hn : n ≠ 0) (p : Bivariate) :
    universal u r (empirical u n p) = p := by
  apply real_ext
  intro w
  rw [universal_eval,physical_at,surface_empirical,average_poly hn]

theorem gaussian_sq (w a : ℝ) (b : Test u) :
    gaussian u r w a (OrderTest.square b) =
      moment a (HalfFock.adj (surface u r w b) * surface u r w b) := by
  rw [gaussian,LinearMap.comp_apply,OrderTest.square,surface_mul,surface_conj]

theorem gaussian_sq_real (w a : ℝ) (b : Test u) :
    (gaussian u r w a (OrderTest.square b)).im = 0 := by
  rw [gaussian_sq,HalfFock.Variance.moment_sq,Complex.ofReal_im]

theorem budget_formula {n : ℕ} (hn : n ≠ 0) (p : Bivariate) (w a : ℝ) :
    gaussian u r w a (OrderTest.square (empirical u n p)) =
      (n:ℂ)⁻¹ * gaussian u r w a (OrderTest.square (canonical u p)) +
      (1-(n:ℂ)⁻¹) * (conj (gaussian u r w a (canonical u p)) * gaussian u r w a (canonical u p)) := by
  rw [gaussian_sq,gaussian_sq,surface_empirical,surface_canonical,average_square _ _ hn,
    gaussian_eval,universal_canonical,diagonal]
  ring
#print axioms empirical_monomial
#print axioms surface_empirical
#print axioms surface_canonical
#print axioms empirical_section
#print axioms gaussian_sq
#print axioms gaussian_sq_real
#print axioms budget_formula
end ADM.Quantum.GravJoint.Local
