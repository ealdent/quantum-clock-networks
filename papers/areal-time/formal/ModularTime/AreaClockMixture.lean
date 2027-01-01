import ModularTime.AreaClockTruncate
import ModularTime.AreaFourLabel

/-! Sharpness against a rare excursion shared by two ordinary
local ambiguity experiments. The common component lowers the
available testing contrast even when measurements are unrestricted. -/
noncomputable section
namespace ModularTime.Gowdy.ClockTrace
open Finset Real Set Sharp
set_option maxHeartbeats 1100000

variable {I : Type*} [Fintype I] {q h g : I → ℝ}
variable {u v r s t c D L E S γ a : ℝ}

def blend (r : ℝ) (p q : I → ℝ) := fun i => (1-r)*p i + r*q i

theorem blend_sum (r : ℝ) {p q : I → ℝ} (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    ∑ i, blend r p q i = 1 := by
  unfold blend
  rw [sum_add_distrib,← mul_sum,← mul_sum,hp,hq]
  ring

theorem blend_loss (hr : r ≤ 1) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (q g : I → ℝ) (x : ℝ) :
    r*mse q g x ≤ mse (blend r p q) g x := by
  unfold mse blend
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (hp i)) (sq_nonneg (g i-x))]

theorem strict {p m q : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hm : ∀ i, 0 ≤ m i)
    (ht : ∑ i, p i = 1) (hs : ∑ i, m i = 1)
    (hq : ∀ i, 0 ≤ q i) (hv : ∑ i, q i = 1)
    (hr : r ∈ Icc (0:ℝ) 1) (g : I → ℝ) (x t c : ℝ) :
    let first := blend r p q
    let second := blend r m q
    t^2+r*c^2 ≤ max (max (mse first g (x+c+t)) (mse first g (x+c-t)))
      (max (mse second g (x-c+t)) (mse second g (x-c-t))) := by
  intro f s
  have h1 := split_risk f g (x+c) t (blend_sum r ht hv)
  have h2 := split_risk s g (x-c) t (blend_sum r hs hv)
  have h3 := split_risk q g x c hv
  have h0 : 0 ≤ mse q g x := sum_nonneg (fun i _ => mul_nonneg (hq i) (sq_nonneg _))
  have h4 : r*mse q g (x+c) ≤ mse f g (x+c) := blend_loss hr.2 hp q g _
  have h5 : r*mse q g (x-c) ≤ mse s g (x-c) := blend_loss hr.2 hm q g _
  have hav (a b : ℝ) : (a+b)/2 ≤ max a b :=
    by linarith only [le_max_left a b,le_max_right a b]
  apply le_trans _ (hav _ _)
  apply le_trans _ (div_le_div_of_nonneg_right
    (add_le_add (hav _ _) (hav _ _)) (by norm_num : (0:ℝ) ≤ 2))
  linarith only [h1,h2,h4,h5,congrArg (r* ·) h3,mul_nonneg hr.1 h0]

/-- A packet with peak probability γ/S and fixed width s. The
two budget inequalities concern averaged excitation and integrated
derivative energy, respectively. -/
theorem feasible (hS : 0 < S) (hγ : 0 ≤ γ) (hs : 0 < s)
    (h1 : L*s ≤ c^2/16) (h2 : L*γ ≤ D^2*s)
    (h3 : u ≤ E-γ*c^2/16) (h4 : v ≤ L*S) :
    u + γ/S*s*v ≤ E ∧ L*(γ/S)*S^a/s ≤ D^2*S^(a-1) := by
  constructor
  · have h := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ γ/S*s)
    rw [show γ/S*s*(L*S) = γ*(L*s) by field_simp] at h
    linarith only [h,h3,mul_le_mul_of_nonneg_left h1 hγ]
  · rw [Real.rpow_sub hS,Real.rpow_one,div_le_iff₀ hs]
    calc
      _ = L*γ*(S^a/S) := by ring
      _ ≤ (D^2*s)*(S^a/S) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring

theorem extra (hS : 0 < S) (ht : t^2=(4*E-γ*c^2/2)/S) :
    t^2 + γ/S*c^2 = (4*E+γ*c^2/2)/S := by
  rw [ht]
  field_simp
  ring

end ModularTime.Gowdy.ClockTrace
