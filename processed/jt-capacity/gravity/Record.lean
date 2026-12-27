import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Real Set
namespace Permanent

def stop (x : ℝ) := x^2*(3-2*x)
def slope (x : ℝ) := 6*x*(1-x)

theorem shape (x : ℝ) (a : 0 ≤ x) (b : x ≤ 1) :
    0 ≤ stop x ∧ stop x ≤ 1 ∧ 0 ≤ (1+x)*slope x ∧
    (1+x)*slope x ≤ 2*(1+stop x) := by
  have c : 0 ≤ 1-x := by linarith
  have d : 0 ≤ 3-2*x := by linarith
  unfold stop slope
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · linarith [show 0 ≤ (1-x)^2*(1+2*x) by positivity]
  · linarith [show 0 ≤ 6*(x-1/2)^2+2*x^3 by positivity]

/-- A channel rises from m to h with a fixed geometric stop. -/
theorem pressure (m h z d : ℝ) (hm : h/2 ≤ m) (mh : m ≤ h)
    (hd : 0 ≤ d) (p : d ≤ 2*(1+z)) :
    0 ≤ (h-m)*d ∧ (h-m)*d ≤ 2*(m+(h-m)*z) := by
  constructor
  · exact mul_nonneg (by linarith) hd
  · nlinarith [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr mh)]

/-- K/Δ² = 1-4 A x² + b x⁴, x=j/Δ, A=1−B/r², b=(Δ/r²)².
    K decreases with j. This gives the derivative lower bound. -/
theorem kernel (A b x y : ℝ) (ha : A ≤ 1) (hb : 0 ≤ b)
    (hc : b ≤ 2*A) (hx : 0 ≤ x) (xy : x ≤ y) (hy : y ≤ 3/8) :
    7/16 ≤ 1-4*A*y^2+b*y^4 ∧
    1-4*A*y^2+b*y^4 ≤ 1-4*A*x^2+b*x^4 := by
  have t : x^2+y^2 ≤ 2 := by nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg y),
      show 0 ≤ b*y^4 by positivity]
  · have h : b*(x^2+y^2) ≤ 4*A := by
      linarith [mul_le_mul_of_nonneg_left t hb]
    linarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ y^2-x^2 by nlinarith)]

/-- Sign of the derivative of (1-b*x⁴)/(1-4*A*x²+b*x⁴)^(3/2).
    This certifies monotone phase increments for the multilevel code. -/
theorem curvature (A b x : ℝ) (hb : 0 ≤ b) (hc : b ≤ 2*A)
    (ha : A ≤ 1) (hx : 0 ≤ x) (h : x ≤ 3/8) :
    0 ≤ 3*(2*A-b*x^2)*(1-b*x^4)-2*b*x^2*(1-4*A*x^2+b*x^4) := by
  have h1 : b*x^2 ≤ A/2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show x^2 ≤ 1/4 by nlinarith) hb]
  have h2 : b*x^4 ≤ 1/2 := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg x),
      mul_le_mul_of_nonneg_right ha (sq_nonneg x)]
  have h3 : 1-4*A*x^2+b*x^4 ≤ 1 := by
    have := (kernel A b 0 x ha hb hc le_rfl hx h).2
    simpa using this
  linarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ b*x^2 by positivity),
    mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-b*x^4 by linarith)
      (show 0 ≤ 2*A-b*x^2 by linarith)]

/-- Existence of two passive calibration parameters, no interval of
    external time. x measures the low-marker phase, y the other. -/
theorem calibrate (H : ℝ) (p : 0 < H) (x : ℝ → ℝ) (y : ℝ → ℝ → ℝ)
    (cx : ContinuousOn x (Icc 0 H)) (x0 : x 0 = 0) (xH : 2*π ≤ x H)
    (cy : ∀ h ∈ Icc 0 H, ContinuousOn (y h) (Icc 0 (2*h)))
    (y0 : ∀ h ∈ Icc 0 H, y h 0 = x h)
    (yH : ∀ h ∈ Icc 0 H, 3*x h ≤ y h (2*h)) :
    ∃ h ∈ Icc 0 H, ∃ a ∈ Icc 0 (2*h), x h = 2*π ∧ y h a = 3*π := by
  obtain ⟨h, hh, he⟩ := intermediate_value_Icc p.le cx
    (show 2*π ∈ Icc (x 0) (x H) from ⟨by linarith [pi_pos],xH⟩)
  obtain ⟨a,aa,ae⟩ := intermediate_value_Icc (show 0 ≤ 2*h by linarith [hh.1]) (cy h hh)
    (show 3*π ∈ Icc (y h 0) (y h (2*h)) from
      ⟨by linarith [pi_pos,y0 h hh], by linarith [pi_pos,yH h hh]⟩)
  exact ⟨h,hh,a,aa,he,ae⟩

theorem phases : cos (2*π) = 1 ∧ sin (2*π) = 0 ∧
    cos (3*π) = -1 ∧ sin (3*π) = 0 := by
  rw [show 3*π=π+2*π by ring, cos_add_two_pi, sin_add_two_pi,
    cos_two_pi,sin_two_pi,cos_pi,sin_pi]
  simp

/-- Joint source weights for the hidden parity i and undisturbed
    correlation k. The likelihood ratio only sees i. -/
def weight (c t i k : ℝ) := (1+c*i)*(1+t*k)/4

theorem sufficient (c t i k : ℝ) :
    weight c t i k = (1+c*i)*weight 0 t i k ∧
    weight c t i 1 + weight c t i (-1) = (1+c*i)/2 := by
  unfold weight
  constructor <;> ring

theorem success (c : ℝ) :
    ((1+c)/2 + 1/2)/2 = 1/2+c/4 := by ring

theorem perfectCancellation (z w : ℝ) :
    z*(cos (2*π)+cos (3*π))+w*(sin (2*π)+sin (3*π)) = 0 := by
  obtain ⟨a,b,c,d⟩ := phases
  rw [a,b,c,d]
  ring

/-- Scalar spectral inequality behind the square-root decoder. -/
theorem decoder (s : ℝ) (hs : 0 ≤ s) :
    (s-1)^2 ≤ (s^2-1)^2 := by
  linarith [show 0 ≤ (s-1)^2*s*(s+2) by positivity]

theorem row (n : ℕ) :
    ∑ i ∈ Finset.range n, 1/((i:ℝ)+1)^2 ≤ 2-2/((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h : 1/((n:ℝ)+1)^2 ≤ 2/((n:ℝ)+1)-2/((n:ℝ)+1+1) := by
      field_simp
      linarith [show 0 ≤ (n:ℝ) by positivity]
    linarith

theorem noisy (e : ℝ) (h : e ≤ 2*(1/8)^2*2) :
    147/160 ≤ (1-1/50)*(1-e) := by linarith

#print axioms shape
#print axioms pressure
#print axioms kernel
#print axioms curvature
#print axioms calibrate
#print axioms phases
#print axioms sufficient
#print axioms success
#print axioms perfectCancellation
#print axioms decoder
#print axioms row
#print axioms noisy
end Permanent
