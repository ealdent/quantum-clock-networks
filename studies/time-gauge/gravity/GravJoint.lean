import GravJointDense

/-! # A faithful positive Hilbert realization of the simultaneous constraint quotient

The rigging inner product is the iterated exponential-law average of products
of the already constructed sharp Gaussian amplitudes. Its radical on tests
is exactly the algebraic constraint span.
-/

noncomputable section
namespace ADM.Quantum.GravJoint
open MeasureTheory Set Filter Polynomial GravStationary
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense poly_mem)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

open Stationary (Critical)
variable (u : Interaction) (r : Critical u)

def packet : Test u →ₗ[ℂ] Space := J.comp (universal u r)

theorem packet_apply (p : Test u) : packet u r p = J (universal u r p) := rfl

theorem packet_eval (p : Test u) :
    ∀ᵐ t ∂μ, ∀ᵐ w ∂μ, packet u r p t w = (physical u r w p).eval (t:ℂ) := by
  rw [packet_apply]
  simpa only [universal_eval] using J_eval (universal u r p)

/-- Each packet is represented almost everywhere by normalized positive
sharp functionals, with scalar standard deviation √t and Chern label w. -/
theorem packet_gaussian (p : Test u) :
    ∀ᵐ t ∂μ, ∀ᵐ w ∂μ, packet u r p t w = gaussian u r w (Real.sqrt t) p := by
  filter_upwards [packet_eval u r p,HalfFock.Dilation.law_pos] with t h ht
  filter_upwards [h] with w e
  rw [e,gaussian_eval,universal_eval,← Complex.ofReal_pow,Real.sq_sqrt ht.le]

theorem inner_packet (p q : Test u) :
    ⟪packet u r p,packet u r q⟫_ℂ =
      ∫ t, ∫ w, conj (gaussian u r w (Real.sqrt t) p) *
        gaussian u r w (Real.sqrt t) q ∂μ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [packet_gaussian u r p,packet_gaussian u r q] with t a b
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a,b] with w e d
  rw [e,d,RCLike.inner_apply,mul_comm]

theorem packet_lift (n : ℕ) (p : Stationary.Test u) :
    packet u r (lift u n p) = tensor (WJ (Stationary.physical u r p)) (WJ (X^n)) := by
  rw [packet_apply,universal_lift,J_monomial]

theorem packet_canonical (p : Bivariate) :
    packet u r (canonical u p) = J p := by
  rw [packet_apply,universal_canonical]

theorem packet_start : packet u r (Weight.start _) = J 1 := by
  rw [packet_apply,universal_unit]

theorem packet_unit : ‖packet u r (Weight.start _)‖ = 1 := by
  rw [packet_start,J_unit]

theorem packet_kernel : LinearMap.ker (packet u r) = constraints u r := by
  ext p
  rw [LinearMap.mem_ker,in_constraints,packet_apply,← map_zero J,J_inj.eq_iff]

theorem packet_joint : Joint u r (packet u r) :=
  (constraints_le u r _).mp (packet_kernel u r).ge

theorem packet_norm_zero (p : Test u) :
    ‖packet u r p‖ = 0 ↔ p ∈ constraints u r := by
  rw [norm_eq_zero,← packet_kernel,LinearMap.mem_ker]

theorem packet_dense : DenseRange (packet u r) := by
  intro x
  apply closure_mono _ (J_dense x)
  rintro _ ⟨p,rfl⟩
  exact ⟨canonical u p,packet_canonical u r p⟩

private def push {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : E ≃ₗ[ℂ] Bivariate) : E →ₗ[ℂ] Space := J.comp f.toLinearMap

private theorem push_inj {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : E ≃ₗ[ℂ] Bivariate) : Function.Injective (push f) := J_inj.comp f.injective

private theorem push_dense {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : E ≃ₗ[ℂ] Bivariate) : DenseRange (push f) := by
  intro x
  apply closure_mono _ (J_dense x)
  rintro _ ⟨p,rfl⟩
  exact ⟨f.symm p,congrArg J (f.apply_symm_apply p)⟩

/-- The quotient is linear. Multiplication of arbitrary test representatives
does not descend (GravStationary.not_ideal). -/
def embed := push (GravStationary.quotient u r)

/-- Apply the embedding on a quotient representative, with the quotient
map unfolded as in GravStationary.quotient_mk. -/
def embed_mk (p : Test u) := congrArg J (GravStationary.quotient_mk u r p)

theorem embed_inj : Function.Injective (embed u r) :=
  push_inj (GravStationary.quotient u r)

theorem embed_dense : DenseRange (embed u r) :=
  push_dense (GravStationary.quotient u r)

#print axioms packet_gaussian
#print axioms inner_packet
#print axioms packet_lift
#print axioms packet_unit
#print axioms packet_kernel
#print axioms packet_joint
#print axioms packet_norm_zero
#print axioms packet_dense
#print axioms embed_mk
#print axioms embed_inj
#print axioms embed_dense
end ADM.Quantum.GravJoint
