import SliceEndpointMomentBase

/-! # The weighted square identity, in noncommuting product order -/
noncomputable section
namespace ADM.Slice.Endpoint
open Pair ContinuousMeter
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : Readout Ω E)

namespace Moment
variable {r s c : C(Ω,ℝ)}

theorem sum_zero {x y z : E}
    (hy : D.avg r y = D.avg (r*s) x) (hz : D.avg (r*s) z = D.avg (r*s*c) x)
    (hk : D.avg (r*s*((4:ℝ) • (c*c)+s)) x =
      (4:ℝ) • D.avg (r*s*c) z + D.avg (r*s) y) :
    D.variance s r x y + 4 * D.variance c (r*s) x z = 0 := by
  have ha : D.form r y y = D.form (r*s) x y := by
    rw [D.form_symm (r*s),Readout.form,Readout.form,hy]
  have hb : D.form (r*s) z z = D.form (r*s*c) x z := by
    rw [D.form_symm (r*s*c),Readout.form,Readout.form,hz]
  have ht : D.form (r*s*((4:ℝ) • (c*c)+s)) x x =
      4 * D.form (r*s*c) x z + D.form (r*s) x y := by
    rw [Readout.form,hk,inner_add_right,Complex.add_re,inner_smul_right_eq_smul,
      Complex.smul_re,smul_eq_mul]
    rfl
  rw [mul_add,mul_smul_comm,← mul_assoc (r*s) c c,D.form_add,D.form_smul] at ht
  rw [Readout.variance,Readout.variance,ha,hb]
  linarith only [ht]

/-- AB is self-adjoint by the lower moment identity, so BA = AB.
This does not use commutation with the third moment. -/
theorem reverse (hp : D.avg (r*r*s) = D.avg r * D.avg (r*s)) :
    D.avg (r*r*s) = D.avg (r*s) * D.avg r := by
  have h := congrArg star hp
  rwa [star_mul,(D.self _).star_eq,(D.self _).star_eq,(D.self _).star_eq] at h

/-- Centers are B²v and JAv at the argument BAv. Taking the adjoint of
the supplied identity puts K in exactly the required position. -/
theorem centers
    (hBJ : Commute (D.avg (r*s)) (D.avg (r*s*c)))
    (hm : D.avg r * D.avg (r*s) * D.avg (r*s*((4:ℝ) • (c*c)+s)) =
      (4:ℝ) • (D.avg r * (D.avg (r*s*c) * D.avg (r*s*c))) + D.avg (r*s)^3)
    (hp : D.avg (r*r*s) = D.avg r * D.avg (r*s)) (v : E) :
    D.variance s r (D.avg (r*r*s) v) (D.avg (r*s) (D.avg (r*s) v)) +
      4 * D.variance c (r*s) (D.avg (r*r*s) v) (D.avg (r*s*c) (D.avg r v)) = 0 := by
  apply sum_zero D
  · rw [hp]
    exact DFunLike.congr_fun (hp.symm.trans (reverse D hp)) (D.avg (r*s) v)
  · rw [reverse D hp,← ContinuousLinearMap.mul_apply (D.avg (r*s)),hBJ.eq]
    rfl
  · have h := congrArg star hm
    simp only [star_mul,star_add,star_smul,star_trivial,star_pow,(D.self _).star_eq] at h
    rw [reverse D hp]
    have he := DFunLike.congr_fun h v
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,pow_succ,pow_zero] at he
    exact he

#print axioms sum_zero
#print axioms reverse
#print axioms centers

end Moment
end ADM.Slice.Endpoint
