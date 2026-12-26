import ClockFlow.TubeFace

/-! The integral along the real chord is the value on the real
parameter of a holomorphic function. The chord itself need not be
holomorphic in that parameter. -/
noncomputable section
namespace ClockFlow.Tube
open Complex Filter Topology Set MeasureTheory Metric
variable {s : Set ℂ} {z w d : ℂ} {a b h x y : ℝ}
variable {F G : ℂ × ℂ → ℂ} {n : ℕ}

def frame (h : ℝ) (n : ℕ) (F : ℂ × ℂ → ℂ) (d : ℂ) :=
  (∫ x in (0:ℝ)..1, integrand n F d (x+h*I)) -
  I*(∫ y in (0:ℝ)..h, integrand n F d (1+y*I)) +
  I*(∫ y in (0:ℝ)..h, integrand n F d (y*I))

def moment (n : ℕ) (F : ℂ × ℂ → ℂ) (a : ℝ) :=
  ∫ x in (0:ℝ)..1, (x:ℂ)^n * F (x,tilt a x)

namespace Face
variable (g : Face h F)
include g

theorem edge (n : ℕ) : AnalyticOnNhd ℂ (frame h n F) oval := by
  have u := g.line (a := 0) (b := 1) n (L := fun x => x+h*I) (by fun_prop) (by
    intro x k
    simp [rim,panel] at *
    exact k)
  have r := g.line (a := 0) (b := h) n (L := fun y => 1+y*I) (by fun_prop) (by
    intro y k
    simpa [rim,panel] using k)
  have l := g.line (a := 0) (b := h) n (L := fun y => y*I) (by fun_prop) (by
    intro y k
    simpa [rim,panel] using k)
  exact (u.sub (analyticOnNhd_const.mul r)).add (analyticOnNhd_const.mul l)

theorem recover (n : ℕ) (e : |a| < 1) : frame h n F a = moment n F a := by
  have c : ContinuousOn (integrand n F a) (uIcc (0:ℝ) 1 ×ℂ uIcc 0 h) := by
    intro z hz
    have k : panel h z := ⟨by simpa using hz.1,hz.2⟩
    exact ((g.joint n ((real_oval a).mpr e) k).comp (x := z)
      ((continuousAt_const (y := (a:ℂ))).prodMk continuousAt_id)).continuousWithinAt
  have q : DifferentiableOn ℂ (integrand n F a) (Ioo (0:ℝ) 1 ×ℂ Ioo (min 0 h) (max 0 h)) := by
    intro z hz
    apply (g.vertical n e ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩ _).differentiableWithinAt
    have t := hz.2
    rcases g.sign with rfl | rfl <;> norm_num at t <;> linarith
  have l := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (integrand n F a) 0 (1+h*I) (by simpa using c) (by simpa using q)
  simp only [zero_re,zero_im,add_re,add_im,one_re,one_im,mul_re,mul_im,I_re,I_im,
    ofReal_re,ofReal_im,ofReal_zero,ofReal_one,zero_mul,zero_add,sub_zero,add_zero,
    mul_zero,mul_one,smul_eq_mul] at l
  have m : moment n F a = ∫ x in (0:ℝ)..1, integrand n F a x := by
    unfold moment
    apply intervalIntegral.integral_congr
    intro x _
    simp only [integrand,real_warp]
  rw [m,frame]
  linear_combination -l

end Face
end ClockFlow.Tube
