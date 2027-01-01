import ClockFlow.ContourSide

/-! Deform a timelike segment in null coordinates, pinning its
endpoints. The complex parameter domain reaches every real |d|<1. -/
noncomputable section
namespace ClockFlow.Tube
open Complex Filter Topology Set MeasureTheory Metric
variable {s : Set ℂ} {z w d : ℂ} {a b h x y : ℝ}

def oval := {d : ℂ | ‖d‖+2*|d.im| < 1}
def warp (d z : ℂ) := (1+d)*z/(1+d*(2*z-1))
def tilt (a x : ℝ) := (1+a)*x/(1+a*(2*x-1))

theorem open_oval : IsOpen oval :=
  isOpen_lt (continuous_norm.add (continuous_const.mul continuous_im.abs)) continuous_const

theorem zero_oval : (0:ℂ) ∈ oval := by simp [oval]
theorem real_oval (a : ℝ) : (a:ℂ) ∈ oval ↔ |a|<1 := by simp [oval,Real.norm_eq_abs]

theorem connected : IsPreconnected oval := by
  have c : Convex ℝ oval := by
    intro d hd w hw a b ha hb l
    change ‖d‖+2*|d.im|<1 at hd
    change ‖w‖+2*|w.im|<1 at hw
    change ‖a • d + b • w‖+2*|(a • d + b • w).im|<1
    have r := norm_add_le (a • d) (b • w)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb] at r
    rw [add_im,smul_im,smul_im,smul_eq_mul,smul_eq_mul]
    have t := abs_add_le (a*d.im) (b*w.im)
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at t
    rcases ha.eq_or_lt with h|h
    · have u : b=1 := by linarith
      subst a b
      linarith
    nlinarith only [r,t,l,mul_lt_mul_of_pos_left hd h,mul_le_mul_of_nonneg_left hw.le hb]
  exact c.isPreconnected

def box (z : ℂ) := 0 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ 1

theorem no_pole (e : d ∈ oval) (k : box z) : 1+d*(2*z-1) ≠ 0 := by
  change ‖d‖+2*|d.im|<1 at e
  have f : |2*z.re-1| ≤ 1 := abs_le.mpr ⟨by linarith [k.1],by linarith [k.2.1]⟩
  have r := abs_le.mp (show |d.re*(2*z.re-1)| ≤ ‖d‖ by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) f).trans (abs_re_le_norm _))
  have t := abs_le.mp (show |d.im*z.im| ≤ |d.im| by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) k.2.2)
  intro g
  have q := congrArg Complex.re g
  simp at q
  linarith only [e,q,r.1,t.2]

theorem lower (p : |a|<1) (k : x ∈ Icc (0:ℝ) 1) : 0 < 1+a*(2*x-1) := by
  have f : |2*x-1| ≤ 1 := abs_le.mpr ⟨by linarith [k.1],by linarith [k.2]⟩
  have l : |a*(2*x-1)| ≤ |a| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) f
  linarith [(abs_le.mp l).1]

theorem real_warp (a x : ℝ) : warp a x = ↑(tilt a x) := by simp [tilt,warp]

theorem tilt_moves (p : |a|<1) (k : x ∈ Icc (0:ℝ) 1) : tilt a x ∈ Icc (0:ℝ) 1 := by
  have r := abs_lt.mp p
  have f := lower p k
  rw [tilt,mem_Icc,le_div_iff₀ f,div_le_iff₀ f]
  constructor <;> nlinarith [k.1,k.2]

theorem endpoints (e : d ∈ oval) : warp d 0=0 ∧ warp d 1=1 := by
  have k := no_pole e (z := 1) (by simp [box])
  simp only [warp,mul_zero,zero_div,mul_one]
  norm_num at k ⊢
  exact div_self k

end ClockFlow.Tube
