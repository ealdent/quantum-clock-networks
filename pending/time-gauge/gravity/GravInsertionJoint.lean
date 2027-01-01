import GravFiniteRead
import GravInsertionDensity

/-! # Scalar position insertions imitate arbitrary actions before quotienting -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense)
open scoped Topology InnerProductSpace ComplexConjugate
open Weight
open Stationary (Critical)
open HalfFock (P)
open HalfFock.Variance (poly)
open HalfFock.Insertion (Index refining)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

variable (u : Interaction) (r : Critical u)

def insertScalar (c : P) : Operator u := multiply u (scalarSection u c)

theorem insertScalar_built (c : P) : Built u r (insertScalar u c) :=
  .position _

theorem surface_insertScalar (c : P) (p : Test u) (w : ℝ) :
    surface u r w (insertScalar u c p) = c * surface u r w p := by
  change surface u r w (OrderTest.times (scalarSection u c) p) = _
  rw [surface_mul,scalar_right]

theorem insert_lift (c : P) (n : ℕ) (p : Stationary.Test u) :
    universal u r (insertScalar u c (lift u n p)) =
      monomial n (poly (c * Stationary.surface u r p)) := by
  apply real_ext
  intro w
  rw [universal_eval,physical_at,surface_insertScalar,surface_lift,mul_smul_comm,map_smul,
    at_monomial]

/-- Extend a scalar output map coefficientwise, preserving the gravitational
factor. No boundedness of the scalar map is required on the polynomial inputs. -/
def output (F : ℂ[X] →ₗ[ℂ] Weighted) : Bivariate →ₗ[ℂ] Space :=
  Polynomial.lsum fun n => (Rate.attach (WJ (X^n))).toLinearMap.comp F

theorem output_monomial (F : ℂ[X] →ₗ[ℂ] Weighted) (n : ℕ) (p : ℂ[X]) :
    output F (monomial n p) = tensor (F p) (WJ (X^n)) := by
  rw [output,Polynomial.lsum_apply,Polynomial.sum_monomial_index]
  · rfl
  exact map_zero _

theorem arbitrary (F : ℂ[X] →ₗ[ℂ] Weighted) :
    ∃ c : Index → P, ∀ p : Test u,
      Tendsto (fun i => packet u r (insertScalar u (c i) p))
        refining (𝓝 (output F (universal u r p))) := by
  obtain ⟨c,hc⟩ := HalfFock.Insertion.arbitrary F
  refine ⟨c,fun p => ?_⟩
  refine lift_induction u (fun q =>
    Tendsto (fun i => packet u r (insertScalar u (c i) q))
      refining (𝓝 (output F (universal u r q)))) ?_ ?_ ?_ p
  · intro n q
    simp only [packet_apply,insert_lift,J_monomial,universal_lift,output_monomial,
      Stationary.physical_at]
    exact ((Rate.attach (WJ (X^n))).continuous.tendsto _).comp (hc (Stationary.surface u r q))
  · intro x y hx hy
    simp only [map_add]
    exact hx.add hy
  · intro a x hx
    simp only [map_smul]
    exact hx.const_smul a

private def actOn (U : Weighted ≃ₗᵢ[ℂ] Weighted) : ℂ[X] →ₗ[ℂ] Weighted :=
  U.toLinearEquiv.toLinearMap.comp WJ

private theorem actOn_apply (U : Weighted ≃ₗᵢ[ℂ] Weighted) (p : ℂ[X]) :
    actOn U p = U (WJ p) := rfl

def flowAction (s : ℝ) : ℂ[X] →ₗ[ℂ] Weighted :=
  actOn (HalfFock.Dilation.evolution ((3/2)*s))

theorem output_flow (s : ℝ) (p : Bivariate) :
    output (flowAction s) p = Rate.evolve s (J p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | monomial n f => rw [output_monomial,J_monomial,Rate.evolve_tensor,flowAction,actOn_apply]

theorem imitate (s : ℝ) :
    ∃ c : Index → P, ∀ p : Test u,
      Tendsto (fun i => packet u r (insertScalar u (c i) p))
        refining (𝓝 (Rate.evolve s (packet u r p))) := by
  obtain ⟨c,hc⟩ := arbitrary u r (flowAction s)
  refine ⟨c,fun p => ?_⟩
  rw [packet_apply u r p,← output_flow]
  exact hc p
#print axioms insertScalar_built
#print axioms surface_insertScalar
#print axioms insert_lift
#print axioms output_monomial
#print axioms arbitrary
#print axioms output_flow
#print axioms imitate
end ADM.Quantum.GravJoint.Local
