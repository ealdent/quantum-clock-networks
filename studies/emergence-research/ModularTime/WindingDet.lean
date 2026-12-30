import ModularTime.WindingResidual

noncomputable section
namespace ModularTime.Windings
open Real

variable {t B h ρ u v w f g : ℝ}

/-- How close to a rational alignment can the target angle be? -/
def separation (t B ρ : ℝ) := ∀ q r : ℤ, q ≠ 0 → |(q:ℝ)| ≤ 3*B → ρ ≤ |4*t*q-r|

structure Scale (t B ρ h : ℝ) : Prop where
  angle : 0 < C t*S t
  budget : 1 ≤ B
  rate : ρ ≤ 1
  positive : 0 < h
  small : 4096*B*h ≤ ρ
  sep : separation t B ρ

theorem Scale.width (s : Scale t B ρ h) : h ≤ 1/4096 := by
  linarith [s.rate,s.small,mul_le_mul_of_nonneg_right s.budget s.positive.le]

private lemma estimate {a b x y : ℝ} (p : 1 ≤ B) (q : h ≤ 1/4096)
    (l : |x| ≤ B) (m : |y| ≤ B) (s : |x-a| ≤ h) (r : |y-b| ≤ h) :
    |x*y-a*b| ≤ 3*B*h := by
  have z : |a| ≤ 2*B := by
    rw [show a = x-(x-a) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have t := (abs_nonneg _).trans s
  rw [show x*y-a*b = (x-a)*y+a*(y-b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul s m (abs_nonneg _) t, mul_le_mul z r (abs_nonneg _) (by linarith : 0 ≤ 2*B)]

theorem sameInteger (s : Scale t B ρ h)
    (fu : |f*u| ≤ B) (fv : |f*v| ≤ B) (gu : |g*u| ≤ B) (gv : |g*v| ≤ B)
    (i j m n : ℤ) (a : |f*u-(i+1/4)| ≤ h) (b : |f*v-(j+t)| ≤ h)
    (c : |g*u-(m+1/4)| ≤ h) (d : |g*v-(n+t)| ≤ h) : i = m := by
  have bound : |((i-m:ℤ):ℝ)| ≤ 3*B := by
    push_cast
    rw [show (i:ℝ)-m = f*u-g*u-((f*u-(i+1/4))-(g*u-(m+1/4))) by ring]
    exact (abs_sub _ _).trans (by
      linarith [abs_sub (f*u) (g*u), abs_sub (f*u-(i+1/4)) (g*u-(m+1/4)),s.width,s.budget])
  by_contra ne
  let N := 4*m*j + j - 4*i*n - n
  have k := s.sep (i-m) N (sub_ne_zero.mpr ne) bound
  have e := estimate s.budget s.width fu gv a d
  have r := estimate s.budget s.width gu fv c b
  have id : 4*t*((i-m:ℤ):ℝ)-N =
      4*((g*u*(f*v)-(m+1/4)*(j+t))-(f*u*(g*v)-(i+1/4)*(n+t))) := by
    unfold N; push_cast; ring
  rw [id,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at k
  have v := (abs_sub _ _).trans (add_le_add r e)
  linarith [s.small, mul_pos (by linarith [s.budget] : 0 < B) s.positive]

private lemma quarter (i : ℤ) : 1/4 ≤ |(i:ℝ)+1/4| := by
  rcases lt_or_ge i 0 with h|h
  · have : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
    linarith [neg_le_abs ((i:ℝ)+1/4)]
  · have : 0 ≤ (i:ℝ) := by exact_mod_cast h
    linarith [le_abs_self ((i:ℝ)+1/4)]

theorem nearby (s : Scale t B ρ h) (fw : |f*w| ≤ B)
    (i : ℤ) (a : |f*u-(i+1/4)| ≤ h) (c : |g*u-(i+1/4)| ≤ h) :
    |C (f*w) - C (g*w)| ≤ 1/32 := by
  have j : 1/8 ≤ |f*u| := by
    have z := abs_sub (f*u) (f*u-(i+1/4))
    rw [sub_sub_cancel] at z
    linarith [quarter i,s.width]
  have l := abs_sub (f*u-(i+1/4)) (g*u-(i+1/4))
  rw [sub_sub_sub_cancel_right] at l
  have r : |f*w-g*w| * |f*u| ≤ 2*h*B := by
    rw [← abs_mul,show (f*w-g*w)*(f*u) = (f*u-g*u)*(f*w) by ring,abs_mul]
    exact mul_le_mul (by linarith) fw (abs_nonneg _) (by linarith [s.positive])
  have t := mul_le_mul_of_nonneg_left j (abs_nonneg (f*w-g*w))
  linarith [lipschitz (f*w) (g*w),s.small,s.rate]

end ModularTime.Windings

