import ModularTime.SumSlope

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

variable {f g : ℝ → ℂ} {A B z : ℂ}

def quotient (g : ℝ → ℂ) (B z : ℂ) (x : ℝ) := g x / Complex.exp (z*x) - B

theorem quotient_law (k : A ≠ 0) (e : ∀ᵐ x ∂line, f x = A * Complex.exp (z*x))
    (p : tangent A f B g) : plus (quotient g B z) := by
  filter_upwards [p,e,shifted e] with x m u j
  filter_upwards [m,e,j] with y r v w
  rw [u,v,w,Complex.ofReal_add,mul_add,Complex.exp_add] at r
  unfold quotient
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]
  have a := Complex.exp_ne_zero (z*x)
  have b := Complex.exp_ne_zero (z*y)
  field_simp
  apply mul_left_cancel₀ k
  linear_combination -r

theorem quot_integrable (l : LocallyIntegrable g volume) (B z : ℂ) :
    LocallyIntegrable (quotient g B z) volume := by
  have k : Continuous (fun x : ℝ => (Complex.exp (z*x))⁻¹) := by
    apply Continuous.inv₀ (by fun_prop) (fun x => Complex.exp_ne_zero _)
  unfold quotient
  simp_rw [div_eq_mul_inv]
  apply LocallyIntegrable.sub _ continuous_const.locallyIntegrable
  exact locallyIntegrable_iff.mpr fun _ v =>
    (l.integrableOn_isCompact v).mul_continuousOn k.continuousOn v

/-- The linear test on a single extra vector yields exactly a
two-dimensional space. The second coordinate is multiplication by x. -/
theorem plane (k : A ≠ 0) (e : ∀ᵐ x ∂line, f x = A * Complex.exp (z*x))
    (l : LocallyIntegrable g volume) :
    tangent A f B g ↔ ∃ C : ℂ, ∀ᵐ x ∂line, g x = (B+C*x) * Complex.exp (z*x) := by
  constructor
  · intro p
    obtain ⟨C,h⟩ := additive (quot_integrable l B z) (quotient_law k e p)
    refine ⟨C,?_⟩
    filter_upwards [h] with x r
    rw [quotient,sub_eq_iff_eq_add,div_eq_iff (Complex.exp_ne_zero _),add_comm] at r
    exact r
  rintro ⟨C,h⟩
  filter_upwards [e,h,shifted e,shifted h] with x v b a d
  filter_upwards [e,h,a,d] with y t j m r
  rw [v,b,t,j,m,r,Complex.ofReal_add,mul_add z,Complex.exp_add]
  ring

end ModularTime.RayModel
end
