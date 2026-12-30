import ModularTime.ChainTone

noncomputable section
namespace ModularTime.Endpoints
open Real MeasureTheory Filter

def loss (t x : ℝ) := 1-cos (t*x)
def deficit (μ : Measure ℝ) (t : ℝ) := ∫ x, loss t x ∂μ

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem loss_integrable (t : ℝ) : Integrable (loss t) μ := by
  unfold loss
  apply (integrable_const _).sub
  apply Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
  exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _

theorem two_formula (a c : ℝ) :
    2*(cos a-c)^2 = 2*(1-c)^2+4*c*(1-cos a)-(1-cos (2*a)) := by
  rw [cos_two_mul]
  ring

theorem three_formula (a c : ℝ) :
    4*(1-cos a)*(cos a-c)^2 = (4*c^2+8*c+3)*(1-cos a)
      - (2+4*c)*(1-cos (2*a))+(1-cos (3*a)) := by
  rw [cos_two_mul,cos_three_mul]
  ring

/-- This version allows an arbitrary scale and a possible zero line. -/
theorem three_cos {t n w : ℝ}
    (h1 : deficit μ t=w*loss t n)
    (h2 : deficit μ (2*t)=w*loss (2*t) n)
    (h3 : deficit μ (3*t)=w*loss (3*t) n) :
    ∀ᵐ x ∂μ, cos (t*x)=1 ∨ cos (t*x)=cos (t*n) := by
  let c := cos (t*n)
  let a := 4*c^2+8*c+3
  let b := 2+4*c
  let F := fun x => (a*loss t x-b*loss (2*t) x)+loss (3*t) x
  have i : Integrable (fun x => a*loss t x) μ := (loss_integrable t).const_mul a
  have j : Integrable (fun x => b*loss (2*t) x) μ := (loss_integrable _).const_mul b
  have val (x : ℝ) : F x=4*(1-cos (t*x))*(cos (t*x)-c)^2 := by
    simpa only [F,a,b,loss,mul_assoc] using (three_formula (t*x) c).symm
  have nn : 0 ≤ F := fun x => by
    rw [Pi.zero_apply,val]
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one _))) (sq_nonneg _)
  have e : (∫ x, F x ∂μ)=0 := by
    have mid : Integrable (fun x => a*loss t x-b*loss (2*t) x) μ := i.sub j
    unfold F
    rw [integral_add mid (loss_integrable _),integral_sub i j,
        integral_const_mul,integral_const_mul]
    unfold deficit at h1 h2 h3
    rw [h1,h2,h3]
    have z : F n=0 := by rw [val,show cos (t*n)-c=0 from sub_self _,zero_pow (by decide),mul_zero]
    unfold F at z
    linear_combination w*z
  have eq := (integral_eq_zero_iff_of_nonneg nn ((i.sub j).add (loss_integrable _))).mp e
  filter_upwards [eq] with x hx
  rw [val,Pi.zero_apply] at hx
  rcases mul_eq_zero.mp hx with h|h
  · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))).symm
  · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp h))

end ModularTime.Endpoints

