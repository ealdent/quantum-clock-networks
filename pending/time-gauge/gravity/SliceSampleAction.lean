import SliceSampleActionPost
import SliceHardyBoostApprox

/-! # Positive-energy promotion of gauge sections by carrier modulation

The boost is followed by the Hardy projection. It is a contraction at
every carrier and becomes isometric on each fixed input in the limit.
-/
noncomputable section
namespace ADM.Slice.Sample
open Filter Set
open scoped Topology ContDiff InnerProductSpace InnerProduct
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {f : Frame} {S : Finset X} {U : Surface → Surface}

def raise (n : ℕ) : Shift.H →L[ℂ] Hardy.Space :=
  (Hardy.embed.toContinuousLinearMap†).comp
    (Gowdy.Weyl.W 0 (n:ℝ)).toLinearIsometry.toContinuousLinearMap

@[simp] theorem raise_apply (n : ℕ) (x : Shift.H) : raise n x = Hardy.lift n x :=
  (Hardy.lift_eq_adjoint n x).symm

theorem raise_norm (n : ℕ) : ‖raise n‖ ≤ 1 := by
  apply (raise n).opNorm_le_bound zero_le_one
  intro x
  rw [raise_apply,Hardy.lift_eq_adjoint,one_mul]
  refine ((Hardy.embed.toContinuousLinearMap†).le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) Hardy.embed.norm_toContinuousLinearMap_le

def promote (f : Frame) (S : Finset X) (n : ℕ) :
    ↥(domain f S Shift.H) →ₗ[ℂ] ↥(domain f S Hardy.Space) := post f S (raise n)

@[simp] theorem promote_apply (f : Frame) (S : Finset X) (n : ℕ)
    (Ψ : ↥(domain f S Shift.H)) (A : Surface) :
    (promote f S n Ψ).val A = Hardy.lift n (Ψ.val A) := raise_apply n _

theorem promote_generator (n : ℕ) (h : ℝ) (hu : Direction f S U)
    (Ψ : ↥(domain f S Shift.H)) :
    promote f S n (generator Shift.H h hu Ψ) =
      generator Hardy.Space h hu (promote f S n Ψ) :=
  post_generator (raise n) h hu Ψ

theorem promote_norm (Ψ : ↥(domain f S Shift.H)) (A : Surface) :
    Tendsto (fun n => ‖(promote f S n Ψ).val A‖) atTop (𝓝 ‖Ψ.val A‖) := by
  simp only [promote_apply]
  exact Hardy.lift_norm _

/-- Intertwining a pair of asymptotically matched fiber operators on each
fixed section, evaluated at an arbitrary surface. -/
theorem promote_approx {B : Pair.Op Hardy.Space} {C : Pair.Op Shift.H}
    (hc : Hardy.Approx B C) (Ψ : ↥(domain f S Shift.H)) (A : Surface) :
    Tendsto (fun n => ‖(post f S B (promote f S n Ψ)).val A -
      (promote f S n (post f S C Ψ)).val A‖) atTop (𝓝 0) := by
  simp only [post_apply,promote_apply]
  exact hc _

#print axioms raise_apply
#print axioms raise_norm
#print axioms promote_generator
#print axioms promote_norm
#print axioms promote_approx
end ADM.Slice.Sample
