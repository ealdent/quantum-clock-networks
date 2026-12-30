import ModularTime.CliffDistinct

noncomputable section
namespace ModularTime.Clifford.Cosine
open Real Set Submodule
open scoped InnerProductSpace
variable {K : Type*} [Fintype K]

theorem unequal {x y b d : ℝ} (p : 0<x) (q : 0<y) (z : x≠y)
    (all : ∀ t : ℝ, b * sin (x*t)^2 = d * sin (y*t)^2) : b=0 := by
  let t := (π/2)/(x+y)
  have r : 0<t := by unfold t; positivity
  have e : x*t+y*t=π/2 := by rw [← add_mul];unfold t;field_simp
  have m := mul_pos p r
  have n := mul_pos q r
  have k : cos (x*t)≠cos (y*t) := fun h => z (mul_right_cancel₀ r.ne'
    (strictAntiOn_cos.injOn ⟨m.le,by linarith⟩ ⟨n.le,by linarith⟩ h))
  have w : cos (x*t)^2≠cos (y*t)^2 := by
    intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with l|l
    · exact k l
    have u := cos_pos_of_mem_Ioo (x:=x*t) ⟨by linarith,by linarith⟩
    have v := cos_pos_of_mem_Ioo (x:=y*t) ⟨by linarith,by linarith⟩
    linarith
  have a := all (2*t)
  rw [mul_left_comm x,mul_left_comm y,sin_two_mul,sin_two_mul] at a
  have h : b * sin (x*t)^2 * (cos (x*t)^2-cos (y*t)^2) = 0 := by
    rw [mul_sub,all t]
    linarith only [a,congrArg (fun z => z*cos (x*t)^2) (all t)]
  have l : sin (x*t)≠0 := (sin_pos_of_pos_of_lt_pi m (by linarith)).ne'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
    (sub_ne_zero.mpr w))).resolve_right (pow_ne_zero _ l)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] realSpace

theorem even_cost (g y u v : H) (a b c s r d : ℝ) (w : ‖g‖=1)
    (p : ⟪g,u⟫_ℝ=0) (q : ⟪y,v⟫_ℝ=0) :
    ‖(a*c) • g + (a*s) • y + ((b*r) • u + (b*d) • v)‖^2+
    ‖(a*c) • g + (a*(-s)) • y + ((b*r) • u + (b*(-d)) • v)‖^2 =
    2*(a^2*c^2+a^2*s^2*‖y‖^2+b^2*r^2*‖u‖^2+b^2*d^2*‖v‖^2) := by
  simp only [norm_add_sq_real,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,w,p,q,mul_pow,sq_abs]
  ring

theorem same_norm {x z a b : ℝ} (p : 0<x) (q : 0<z) (h : x≠z) (e : a≠0)
    {g y u v : H} (w : ‖g‖=1) (f : ⟪g,u⟫_ℝ=0) (d : ⟪y,v⟫_ℝ=0)
    (m : ∀ t : ℝ, ‖(a*cos (x*t)) • g+(a*sin (x*t)) • y+
        ((b*cos (z*t)) • u + (b*sin (z*t)) • v)‖ = 1) :
    ‖y‖^2=1 := by
  have j := m 0
  simp only [mul_zero,cos_zero,sin_zero] at j
  have k := even_cost g y u v a b 1 0 1 0 w f d
  simp only [neg_zero,mul_zero,j] at k
  have l : ∀ t : ℝ, a^2*(‖y‖^2-1)*sin (x*t)^2=
      b^2*(‖u‖^2-‖v‖^2)*sin (z*t)^2 := by
    intro t
    have o := even_cost g y u v a b (cos (x*t)) (sin (x*t)) (cos (z*t)) (sin (z*t)) w f d
    have i := m (-t)
    simp only [mul_neg,cos_neg,sin_neg] at i
    simp only [mul_neg] at o
    have mt := m t
    rw [mt,i,cos_sq',cos_sq'] at o
    linarith only [o,k]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (unequal p q h l)).resolve_left (pow_ne_zero _ e))

end ModularTime.Clifford.Cosine

