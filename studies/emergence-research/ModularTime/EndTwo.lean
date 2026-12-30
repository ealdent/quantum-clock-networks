import ModularTime.EndCosine

noncomputable section
namespace ModularTime.Endpoints
open Real MeasureTheory Filter

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem two_cos {t n : ℝ}
    (h1 : deficit μ t=loss t n) (h2 : deficit μ (2*t)=loss (2*t) n) :
    ∀ᵐ x ∂μ, cos (t*x)=cos (t*n) := by
  let c := cos (t*n)
  let F := fun x => 2*(1-c)^2 + 4*c*loss t x-loss (2*t) x
  have i : Integrable (fun x => 4*c*loss t x) μ := (loss_integrable _).const_mul _
  have j : Integrable (fun x => 2*(1-c)^2+4*c*loss t x) μ := (integrable_const _).add i
  have val (x : ℝ) : F x=2*(cos (t*x)-c)^2 := by
    simpa only [F,loss,mul_assoc] using (two_formula (t*x) c).symm
  have nn : 0 ≤ F := fun x => by
    rw [Pi.zero_apply,val]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  have e : (∫ x, F x ∂μ)=0 := by
    unfold F
    rw [integral_sub j (loss_integrable _),integral_add (integrable_const _) i,
        integral_const_mul (4*c),integral_const]
    unfold deficit at h1 h2
    rw [h1,h2]
    have z : F n=0 := by rw [val,show cos (t*n)-c=0 from sub_self _,zero_pow (by decide),mul_zero]
    simpa [F] using z
  have eq := (integral_eq_zero_iff_of_nonneg nn (j.sub (loss_integrable _))).mp e
  filter_upwards [eq] with x hx
  rw [val,Pi.zero_apply] at hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left (by norm_num)))

end ModularTime.Endpoints

