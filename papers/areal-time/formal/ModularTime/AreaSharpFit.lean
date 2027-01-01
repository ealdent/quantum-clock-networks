import ModularTime.AreaSharpScore
import ModularTime.AreaEnvelope

/-! Two ways to avoid the factor two from generic nearest-point
fitting. A sign equation accommodates an unknown common gain, and a
scalar Lipschitz extension accommodates an unknown momentum shift. -/
noncomputable section
namespace ModularTime.Gowdy.Sharp
open Real Finset Set Meter
set_option maxHeartbeats 900000

theorem sign_bound {x y S T a : ℝ} (h : (y-x)*T ≤ 0)
    (hs : a*(y-x)^2 ≤ (y-x)*(T-S)) :
    a*|y-x| ≤ |S| := by
  rcases le_or_gt y x with hh|hh
  · rw [abs_of_nonpos (sub_nonpos.mpr hh)]
    rcases hh.eq_or_lt with he|he
    · simp [he]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
    linarith only [hs,h,mul_le_mul_of_nonneg_left (le_abs_self S) (sub_pos.mpr he).le]
  · rw [abs_of_pos (sub_pos.mpr hh)]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hh)
    linarith only [hs,h,mul_le_mul_of_nonneg_left (neg_le_abs S) (sub_pos.mpr hh).le]

theorem power_slope {I : Type*} [Fintype I] {x y S T W u v : ℝ}
    (a b e : I → ℝ) (h : (y-x)*T ≤ 0)
    (hT : T-S = ∑ i, a i * ((y-x)*b i/8 + e i))
    (hb : W-u ≤ ∑ i, a i*b i)
    (he : ∑ i, |a i*e i| ≤ |y-x| * v) :
    ((W-u)/8-v)*|y-x| ≤ |S| := by
  apply sign_bound h
  have eq : T-S = (y-x)/8*(∑ i, a i*b i) + ∑ i, a i*e i := by
    rw [hT,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [eq]
  have hx := mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans he)
    (abs_nonneg (y-x))
  rw [← abs_mul,← mul_assoc,← sq,sq_abs] at hx
  linarith only [(abs_le.mp hx).1,mul_le_mul_of_nonneg_left hb (sq_nonneg (y-x))]

variable {T : Type*} {p q v : T → ℝ} {a b C : ℝ}

def recover (p q v : T → ℝ) (a b x y : ℝ) :=
  sInf (range fun s => v s + a*|x-p s| + b*|y-q s|)

theorem extension (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ s t, |v s-v t| ≤ a*|p s-p t| + b*|q s-q t|) (t : T) (x y : ℝ) :
    |recover p q v a b x y-v t| ≤ a*|x-p t|+b*|y-q t| := by
  let S := range (fun s => v s+a*|x-p s|+b*|y-q s|)
  have hx : (v t+a*|x-p t|+b*|y-q t|) ∈ S := ⟨t,rfl⟩
  have hl : v t-(a*|x-p t|+b*|y-q t|) ∈ lowerBounds S := by
    rintro _ ⟨s,rfl⟩
    have h1 := abs_sub_le (p s) x (p t)
    have h2 := abs_sub_le (q s) y (q t)
    rw [abs_sub_comm (p s) x] at h1
    rw [abs_sub_comm (q s) y] at h2
    linarith only [(abs_le.mp (h s t)).1,mul_le_mul_of_nonneg_left h1 ha,
      mul_le_mul_of_nonneg_left h2 hb]
  unfold recover
  rw [abs_le]
  exact ⟨by linarith only [le_csInf ⟨_,hx⟩ hl],by linarith only [csInf_le ⟨_,hl⟩ hx]⟩

/-- Primary inverse derivative k and a lower precision nuisance
coordinate. Vanishing sensitivity of the nuisance coordinate to
the target retains the leading constant. -/
theorem eliminate {x y s t k δ : ℝ} (hc : 0 ≤ C)
    (h : k*x ≤ s+C*y) (h' : y ≤ t+δ*x) (hk : 0 < k-C*δ) :
    x ≤ (1/(k-C*δ))*s + (C/(k-C*δ))*t := by
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_left h' hc]

theorem cap_errors {x y z D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : |z| ≤ a*|x|+b*|y|) (hd : |z| ≤ D) :
    |z| ≤ min D (a*|x|) + min D (b*|y|) := by
  have hx := mul_nonneg ha (abs_nonneg x)
  have hy := mul_nonneg hb (abs_nonneg y)
  rcases le_total D (a*|x|) with h1|h1
  · rw [min_eq_left h1]
    exact hd.trans (le_add_of_nonneg_right (le_min ((abs_nonneg z).trans hd) hy))
  rw [min_eq_right h1]
  rcases le_total D (b*|y|) with h2|h2
  · rw [min_eq_left h2]
    exact hd.trans (le_add_of_nonneg_left hx)
  rwa [min_eq_right h2]

end ModularTime.Gowdy.Sharp
