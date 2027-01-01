import ModularTime.AreaDateDeparture

/-! A constant-speed interpolation on the unit sphere. Vectors have been
rephased so that their inner product is the cosine of the projective angle. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x y : E} {a : ℝ}

def left (a t : ℝ) := sin ((1-t)*a)/sin a
def right (a t : ℝ) := sin (t*a)/sin a
def curve (x y : E) (a t : ℝ) := left a t • x + right a t • y
def speed (x y : E) (a t : ℝ) :=
    (-a*cos ((1-t)*a)/sin a) • x + (a*cos (t*a)/sin a) • y

theorem norm_coordinates (hx : ‖x‖=1) (hy : ‖y‖=1) (he : ⟪x,y⟫_ℝ = cos a)
    (p q : ℝ) : ‖p • x+q • y‖^2 = (p+q*cos a)^2+(q*sin a)^2 := by
  rw [norm_add_sq_real,norm_smul,norm_smul,hx,hy,real_inner_smul_left,
    real_inner_smul_right,he,norm_eq_abs,norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs]
  linear_combination -q^2 * sin_sq_add_cos_sq a

theorem components (ha : sin a ≠ 0) (t : ℝ) :
    (left a t+right a t*cos a)^2+(right a t*sin a)^2=1 := by
  have h1 : left a t + right a t*cos a = cos (t*a) := by
    rw [left,right,sub_mul,one_mul,sin_sub]
    field_simp
    ring
  rw [h1,right,div_mul_cancel₀ _ ha,cos_sq_add_sin_sq]

theorem normalized (hx : ‖x‖=1) (hy : ‖y‖=1) (he : ⟪x,y⟫_ℝ = cos a)
    (ha : sin a ≠ 0) (t : ℝ) : ‖curve x y a t‖=1 := by
  have hh : ‖curve x y a t‖^2 = 1 := by
    rw [curve,norm_coordinates hx hy he,components ha]
  nlinarith only [hh,norm_nonneg (curve x y a t)]

theorem speed_norm (hx : ‖x‖=1) (hy : ‖y‖=1) (he : ⟪x,y⟫_ℝ = cos a)
    (ha : sin a ≠ 0) (t : ℝ) : ‖speed x y a t‖^2=a^2 := by
  have h1 : -a*cos ((1-t)*a)/sin a + a*cos (t*a)/sin a*cos a = -a*sin (t*a) := by
    rw [sub_mul,one_mul,cos_sub]
    field_simp
    ring
  rw [speed,norm_coordinates hx hy he,h1,div_mul_cancel₀ _ ha]
  linear_combination a^2 * sin_sq_add_cos_sq (t*a)

theorem curve_deriv (x y : E) (a t : ℝ) :
    HasDerivAt (curve x y a) (speed x y a t) t := by
  have hl : HasDerivAt (left a) (-a*cos ((1-t)*a)/sin a) t := by
    convert ((((hasDerivAt_id' t).const_sub 1).mul_const a).sin.div_const (sin a)) using 1
    ring
  have hr : HasDerivAt (right a) (a*cos (t*a)/sin a) t := by
    convert (((hasDerivAt_id' t).mul_const a).sin.div_const (sin a)) using 1
    ring
  exact (hl.smul_const x).add (hr.smul_const y)

theorem arc_path [CompleteSpace E] (hx : ‖x‖=1) (hy : ‖y‖=1) (he : ⟪x,y⟫_ℝ = cos a)
    (ha : sin a ≠ 0) :
    Segment (curve x y a) (speed x y a) ∧ curve x y a 0=x ∧
      curve x y a 1=y ∧ action (speed x y a)=a^2 := by
  have hv : Continuous (speed x y a) := by unfold speed; fun_prop
  refine ⟨⟨fun t _ => normalized hx hy he ha t, hv.intervalIntegrable _ _,
    (hv.norm.pow 2).intervalIntegrable _ _, ?_⟩,?_,?_,?_⟩
  · intro p q _ _ _
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => curve_deriv x y a t) (hv.intervalIntegrable _ _)
  · simp [curve,left,right,ha]
  · simp [curve,left,right,ha]
  · simp [action,speed_norm hx hy he ha]

end ModularTime.Gowdy.HistoryReader.Date
