import ClockFlow.TubeMap

/-! On the three outer sides, even complex deformations in the oval
stay in the correct tube. On the bottom use only real deformations. -/
noncomputable section
namespace ClockFlow.Tube
open Complex Filter Topology Set MeasureTheory Metric
variable {s : Set ℂ} {z w d : ℂ} {a b h x y : ℝ}

def pole (h : ℝ) := h=1 ∨ h= -1
def panel (h : ℝ) (z : ℂ) := z.re ∈ Icc (0:ℝ) 1 ∧ z.im ∈ uIcc 0 h
def rim (h : ℝ) (z : ℂ) := panel h z ∧ (z.im=h ∨ z.re=0 ∨ z.re=1)

theorem height (p : pole h) (k : panel h z) :
    box z ∧ h*z.im=|z.im| := by
  have u := k.1
  have v := k.2
  rcases p with rfl|rfl
  · rw [uIcc_of_le zero_le_one] at v
    rw [box,one_mul,abs_of_nonneg v.1]
    exact ⟨⟨u.1,u.2,v.2⟩,rfl⟩
  rw [uIcc_of_ge (by norm_num : (-1:ℝ) ≤ 0)] at v
  rw [box,neg_one_mul,abs_of_nonpos v.2]
  exact ⟨⟨u.1,u.2,by linarith [v.1]⟩,rfl⟩

theorem formula (z d : ℂ) :
    (warp d z).im = ((1-‖d‖^2)*z.im+2*(z.re*(1-z.re)-z.im^2)*d.im)/
      normSq (1+d*(2*z-1)) := by
  rw [warp,div_im,Complex.sq_norm,normSq_apply d]
  simp only [add_re,add_im,one_re,one_im,mul_re,mul_im,sub_re,sub_im,
    re_ofNat,im_ofNat]
  ring

theorem corner (p : pole h) (g : rim h z) (k : z.im=0) : z=0 ∨ z=1 := by
  rcases g.2 with u | u | u
  · rcases p with rfl|rfl <;> linarith
  · left; exact Complex.ext u k
  right; exact Complex.ext u k

theorem bound (p : pole h) (g : rim h z) :
    |z.re*(1-z.re)-z.im^2| ≤ |z.im| := by
  have t := (height p g.1).1.2.2
  have k : z.im^2 ≤ |z.im| := by nlinarith [sq_abs z.im,abs_nonneg z.im]
  have r := g.1.1
  rcases g.2 with u|u|u
  · have l : |z.im|=1 := by rw [u]; rcases p with rfl|rfl <;> norm_num
    apply abs_le.mpr
    constructor <;> nlinarith [r.1,r.2,sq_nonneg z.im]
  · rw [u]; simpa using k
  rw [u]; simpa using k

theorem outer (p : pole h) (g : rim h z) (k : z.im ≠ 0) (e : d ∈ oval) :
    0 < h*(warp d z).im := by
  have r := (height p g.1)
  have v := no_pole e r.1
  have u : 0 < normSq (1+d*(2*z-1)) := normSq_pos.mpr v
  have m : |h|=1 := by rcases p with rfl|rfl <;> norm_num
  have i := mul_le_mul_of_nonneg_right (bound p g) (abs_nonneg d.im)
  have t : |h*((z.re*(1-z.re)-z.im^2)*d.im)| ≤ |z.im| * |d.im| := by
    rwa [abs_mul,m,one_mul,abs_mul]
  change ‖d‖+2*|d.im|<1 at e
  have f : 0 < 1-‖d‖^2-2*|d.im| := by nlinarith [norm_nonneg d,abs_nonneg d.im]
  rw [formula,← mul_div_assoc]
  apply div_pos _ u
  rw [mul_add,mul_left_comm h _ z.im,r.2]
  linarith only [(abs_le.mp t).1,mul_pos f (abs_pos.mpr k)]

theorem inner (p : pole h) (g : panel h z) (k : z.im ≠ 0) (e : |a|<1) :
    0 < h*(warp a z).im := by
  have r := height p g
  have v := no_pole ((real_oval _).mpr e) r.1
  rw [formula,ofReal_im,mul_zero,add_zero,← mul_div_assoc,mul_left_comm h,r.2]
  apply div_pos _ (normSq_pos.mpr v)
  rw [norm_real,Real.norm_eq_abs]
  exact mul_pos (by nlinarith [abs_nonneg a]) (abs_pos.mpr k)

end ClockFlow.Tube
