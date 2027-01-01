import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Real-variable facts behind the entanglement of the scalar field in the
   JT diamond. They concern cross ratios of points on a light ray and on
   the pair of rays. No field, state or entropy is defined here. The
   function that turns a cross ratio into a mutual information is taken
   from the literature and checked numerically in numerics.py. -/
noncomputable section
open Real

namespace Field

/-- Cross ratio of the intervals (a, b) and (c, d) of a line. -/
def cr (a b c d : ℝ) : ℝ := (b - a) * (d - c) / ((c - a) * (d - b))

/-- A linear fractional map. -/
def lf (α β γ δ z : ℝ) : ℝ := (α * z + β) / (γ * z + δ)

/-- Odds of a fraction. Its logarithm is the modular parameter of the
    unit interval. -/
def odds (q : ℝ) : ℝ := q / (1 - q)

/-- The flow that keeps both ends of the unit interval in place. -/
def mob (lam q : ℝ) : ℝ := lam * q / (1 - q + lam * q)

/-- Minus the inner product of two points of the strip in the embedding,
    in units of the squared curvature radius. -/
def xi (τ₁ σ₁ τ₂ σ₂ : ℝ) : ℝ :=
  (cos (τ₁ - τ₂) - sin σ₁ * sin σ₂) / (cos σ₁ * cos σ₂)

/-- Cross ratio of the two rays of the diamond at reading s. -/
def eta (s : ℝ) : ℝ := exp (2 * s) / (1 + exp (2 * s))

/-! ### Cross ratios and the maps that keep them -/

theorem lf_sub (α β γ δ x y : ℝ) (hx : γ * x + δ ≠ 0) (hy : γ * y + δ ≠ 0) :
    lf α β γ δ x - lf α β γ δ y =
      (α * δ - β * γ) * (x - y) / ((γ * x + δ) * (γ * y + δ)) := by
  unfold lf
  rw [div_sub_div _ _ hx hy]
  congr 1
  ring

/-- **A linear fractional map keeps every cross ratio.** -/
theorem cr_lf (α β γ δ a b c d : ℝ) (hdet : α * δ - β * γ ≠ 0)
    (ha : γ * a + δ ≠ 0) (hb : γ * b + δ ≠ 0) (hc : γ * c + δ ≠ 0) (hd : γ * d + δ ≠ 0) :
    cr (lf α β γ δ a) (lf α β γ δ b) (lf α β γ δ c) (lf α β γ δ d) = cr a b c d := by
  unfold cr
  rw [lf_sub α β γ δ b a hb ha, lf_sub α β γ δ d c hd hc, lf_sub α β γ δ c a hc ha,
    lf_sub α β γ δ d b hd hb]
  have e1 : (α * δ - β * γ) * (b - a) / ((γ * b + δ) * (γ * a + δ)) *
      ((α * δ - β * γ) * (d - c) / ((γ * d + δ) * (γ * c + δ))) =
      ((α * δ - β * γ) ^ 2 / ((γ * a + δ) * (γ * b + δ) * (γ * c + δ) * (γ * d + δ))) *
        ((b - a) * (d - c)) := by
    field_simp
  have e2 : (α * δ - β * γ) * (c - a) / ((γ * c + δ) * (γ * a + δ)) *
      ((α * δ - β * γ) * (d - b) / ((γ * d + δ) * (γ * b + δ))) =
      ((α * δ - β * γ) ^ 2 / ((γ * a + δ) * (γ * b + δ) * (γ * c + δ) * (γ * d + δ))) *
        ((c - a) * (d - b)) := by
    field_simp
  have hk : (α * δ - β * γ) ^ 2 / ((γ * a + δ) * (γ * b + δ) * (γ * c + δ) * (γ * d + δ)) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hdet) (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd)
  rw [e1, e2, mul_div_mul_left _ _ hk]

/-- A change of scale and origin keeps every cross ratio. -/
theorem cr_affine (α β a b c d : ℝ) (hα : α ≠ 0) :
    cr (α * a + β) (α * b + β) (α * c + β) (α * d + β) = cr a b c d := by
  unfold cr
  have e1 : (α * b + β - (α * a + β)) * (α * d + β - (α * c + β)) =
      α * α * ((b - a) * (d - c)) := by ring
  have e2 : (α * c + β - (α * a + β)) * (α * d + β - (α * b + β)) =
      α * α * ((c - a) * (d - b)) := by ring
  rw [e1, e2, mul_div_mul_left _ _ (mul_ne_zero hα hα)]

/-- Derivative of a linear fractional map. -/
theorem lf_deriv (α β γ δ x : ℝ) (hx : γ * x + δ ≠ 0) :
    HasDerivAt (lf α β γ δ) ((α * δ - β * γ) / (γ * x + δ) ^ 2) x := by
  have hn : HasDerivAt (fun z : ℝ => α * z + β) α x := by
    simpa using ((hasDerivAt_id' x).const_mul α).add_const β
  have hd : HasDerivAt (fun z : ℝ => γ * z + δ) γ x := by
    simpa using ((hasDerivAt_id' x).const_mul γ).add_const δ
  have h := hn.div hd hx
  have e : (α * δ - β * γ) / (γ * x + δ) ^ 2 =
      (α * (γ * x + δ) - (α * x + β) * γ) / (γ * x + δ) ^ 2 := by
    congr 1
    ring
  rw [e]
  exact h

/-- **The vacuum kernel keeps its form.** The two-point function of the
    current, dx dy / (x - y)², is unchanged by a linear fractional map
    once the two derivatives are included. -/
theorem kernel_lf (α β γ δ x y : ℝ) (hdet : α * δ - β * γ ≠ 0)
    (hx : γ * x + δ ≠ 0) (hy : γ * y + δ ≠ 0) (hxy : x ≠ y) :
    (α * δ - β * γ) / (γ * x + δ) ^ 2 * ((α * δ - β * γ) / (γ * y + δ) ^ 2) /
      (lf α β γ δ x - lf α β γ δ y) ^ 2 = 1 / (x - y) ^ 2 := by
  have h : x - y ≠ 0 := sub_ne_zero.mpr hxy
  rw [lf_sub α β γ δ x y hx hy]
  field_simp

/-! ### One ray: the affine fraction, the buffer and the flow -/

/-- The affine fraction c / U of a cut is its cross ratio with the tip,
    the corner and a far point X, up to a factor that tends to 1 as X
    runs off to the boundary. -/
theorem fraction_cr (c U X : ℝ) (hU : U ≠ 0) (hX : X - c ≠ 0) :
    cr 0 c U X = c / U * ((X - U) / (X - c)) := by
  unfold cr
  rw [sub_zero, sub_zero]
  field_simp

/-- The share of a segment is unchanged by a change of scale and origin,
    the maps that keep the far point in place. -/
theorem share_affine (α β a c U : ℝ) (hα : α ≠ 0) :
    (α * c + β - (α * a + β)) / (α * U + β - (α * a + β)) = (c - a) / (U - a) := by
  have e1 : α * c + β - (α * a + β) = α * (c - a) := by ring
  have e2 : α * U + β - (α * a + β) = α * (U - a) := by ring
  rw [e1, e2, mul_div_mul_left _ _ hα]

/-- **The buffer.** For the tip side (0, p) and the corner side (q, 1) of
    the unit interval, the cross ratio is the ratio of the odds of the two
    edges of the gap between them. -/
theorem buffer (p q : ℝ) (hp : 1 - p ≠ 0) (hq0 : q ≠ 0) (hq : 1 - q ≠ 0) :
    cr 0 p q 1 = odds p / odds q := by
  unfold cr odds
  rw [sub_zero, sub_zero]
  field_simp

/-- In the modular parameter t = log odds, the cross ratio is the
    exponential of minus the width of the gap. -/
theorem buffer_exp (p q t₁ t₂ : ℝ) (hp : 1 - p ≠ 0) (hq0 : q ≠ 0) (hq : 1 - q ≠ 0)
    (h₁ : odds p = exp t₁) (h₂ : odds q = exp t₂) :
    cr 0 p q 1 = exp (-(t₂ - t₁)) := by
  rw [buffer p q hp hq0 hq, h₁, h₂, ← exp_sub]
  congr 1
  ring

/-- The flow multiplies the odds by its parameter. -/
theorem mob_odds (lam q : ℝ) (h : 1 - q + lam * q ≠ 0) (hq : 1 - q ≠ 0) :
    odds (mob lam q) = lam * odds q := by
  have e : 1 - mob lam q = (1 - q) / (1 - q + lam * q) := by
    unfold mob
    field_simp
    ring
  unfold odds
  rw [e]
  unfold mob
  field_simp

/-- The flow leaves the cross ratio of the two sides of a buffer alone. -/
theorem buffer_flow (lam p q : ℝ) (hl : lam ≠ 0)
    (h1 : 1 - p + lam * p ≠ 0) (hp : 1 - p ≠ 0) (h2 : 1 - q + lam * q ≠ 0) (hq : 1 - q ≠ 0) :
    odds (mob lam p) / odds (mob lam q) = odds p / odds q := by
  rw [mob_odds lam p h1 hp, mob_odds lam q h2 hq, mul_div_mul_left _ _ hl]

/-- **A single cut has no invariant.** The flow carries any interior
    point of the unit interval to any other. -/
theorem one_cut (p p' : ℝ) (hp : 0 < p) (hp1 : p < 1) (hp' : 0 < p') (hp'1 : p' < 1) :
    ∃ lam : ℝ, 0 < lam ∧ mob lam p = p' := by
  have h1 : (1 : ℝ) - p' ≠ 0 := (sub_pos.mpr hp'1).ne'
  have h2 : (1 : ℝ) - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hp0 : p ≠ 0 := hp.ne'
  refine ⟨p' * (1 - p) / (p * (1 - p')),
    div_pos (mul_pos hp' (sub_pos.mpr hp1)) (mul_pos hp (sub_pos.mpr hp'1)), ?_⟩
  unfold mob
  have e1 : p' * (1 - p) / (p * (1 - p')) * p = p' * (1 - p) / (1 - p') := by
    field_simp
  have e2 : 1 - p + p' * (1 - p) / (1 - p') = (1 - p) / (1 - p') := by
    field_simp
    ring
  rw [e1, e2]
  field_simp

/-! ### Cuts placed by the metric -/

/-- **The ruler is affine.** Along the right ray, ξ with any fixed point
    of the strip is a constant plus a constant times tan x, and tan x is
    the affine distance from the tip. -/
theorem ruler (x a τ₀ σ₀ : ℝ) (hx : cos x ≠ 0) (h₀ : cos σ₀ ≠ 0) :
    xi (x - a) x τ₀ σ₀ = (cos (a + τ₀) + tan x * (sin (a + τ₀) - sin σ₀)) / cos σ₀ := by
  unfold xi
  have e : cos (x - a - τ₀) = cos x * cos (a + τ₀) + sin x * sin (a + τ₀) := by
    rw [show x - a - τ₀ = x - (a + τ₀) by ring, cos_sub]
  rw [e, tan_eq_sin_div_cos]
  field_simp
  ring

/-- Cuts placed where ξ takes four given values have the cross ratio of
    those values, whatever the reference point and wherever it sits. -/
theorem ruler_cr (A B ξ₁ ξ₂ ξ₃ ξ₄ : ℝ) (hB : B ≠ 0) :
    cr ((ξ₁ - A) / B) ((ξ₂ - A) / B) ((ξ₃ - A) / B) ((ξ₄ - A) / B) = cr ξ₁ ξ₂ ξ₃ ξ₄ := by
  have h := cr_affine (1 / B) (-A / B) ξ₁ ξ₂ ξ₃ ξ₄ (one_div_ne_zero hB)
  have e : ∀ ξ : ℝ, (ξ - A) / B = 1 / B * ξ + -A / B := by
    intro ξ
    ring
  rw [e ξ₁, e ξ₂, e ξ₃, e ξ₄]
  exact h

/-- Cross ratio of the paper's labels 0, 1/3, 2/3 and 1 on a ray of
    half-width 3x, in units of the curvature radius. -/
theorem label_cr (x : ℝ) (hx : x ≠ 0) :
    cr (sinh 0) (sinh x) (sinh (2 * x)) (sinh (3 * x)) =
      (4 * cosh x ^ 2 - 2 * cosh x - 1) / (4 * cosh x * (2 * cosh x ^ 2 - 1)) := by
  have hs : sinh x ≠ 0 := by rwa [Ne, sinh_eq_zero]
  have hsq : sinh x ^ 2 = cosh x ^ 2 - 1 := by
    rw [cosh_sq x]
    ring
  unfold cr
  rw [sinh_zero, sinh_two_mul, sinh_three_mul]
  have e1 : (sinh x - 0) * (4 * sinh x ^ 3 + 3 * sinh x - 2 * sinh x * cosh x) =
      sinh x ^ 2 * (4 * cosh x ^ 2 - 2 * cosh x - 1) := by
    linear_combination (4 * sinh x ^ 2) * hsq
  have e2 : (2 * sinh x * cosh x - 0) * (4 * sinh x ^ 3 + 3 * sinh x - sinh x) =
      sinh x ^ 2 * (4 * cosh x * (2 * cosh x ^ 2 - 1)) := by
    linear_combination (8 * sinh x ^ 2 * cosh x) * hsq
  rw [e1, e2, mul_div_mul_left _ _ (pow_ne_zero 2 hs)]

/-- How far that cross ratio is from its flat value 1/4. -/
theorem label_gap (c : ℝ) (hc : 1 ≤ c) :
    (4 * c ^ 2 - 2 * c - 1) / (4 * c * (2 * c ^ 2 - 1)) - 1 / 4 =
      -((c - 1) * (2 * c ^ 2 - 2 * c - 1)) / (4 * c * (2 * c ^ 2 - 1)) := by
  have h0 : 0 < c := by linarith
  have h2 : 0 < 2 * c ^ 2 - 1 := by nlinarith
  have h0' : c ≠ 0 := h0.ne'
  have h2' : 2 * c ^ 2 - 1 ≠ 0 := h2.ne'
  rw [div_sub_div _ _ (mul_ne_zero (mul_ne_zero four_ne_zero h0') h2') four_ne_zero,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero h0') h2') four_ne_zero)
      (mul_ne_zero (mul_ne_zero four_ne_zero h0') h2')]
  ring

/-- **The paper's labels are not a ruler.** Once the diamond is wide
    enough, the cross ratio of four labels lies strictly below its flat
    value. -/
theorem label_below (c : ℝ) (hc : 1 < c) (h : 0 < 2 * c ^ 2 - 2 * c - 1) :
    (4 * c ^ 2 - 2 * c - 1) / (4 * c * (2 * c ^ 2 - 1)) < 1 / 4 := by
  have h0 : 0 < c := by linarith
  have h2 : 0 < 2 * c ^ 2 - 1 := by nlinarith
  have hd : 0 < 4 * c * (2 * c ^ 2 - 1) := mul_pos (by linarith) h2
  have g := label_gap c hc.le
  have hn : -((c - 1) * (2 * c ^ 2 - 2 * c - 1)) / (4 * c * (2 * c ^ 2 - 1)) < 0 :=
    div_neg_of_neg_of_pos (by nlinarith [mul_pos (sub_pos.mpr hc) h]) hd
  linarith

/-- For a narrower diamond it lies strictly above. -/
theorem label_above (c : ℝ) (hc : 1 < c) (h : 2 * c ^ 2 - 2 * c - 1 < 0) :
    1 / 4 < (4 * c ^ 2 - 2 * c - 1) / (4 * c * (2 * c ^ 2 - 1)) := by
  have h0 : 0 < c := by linarith
  have h2 : 0 < 2 * c ^ 2 - 1 := by nlinarith
  have hd : 0 < 4 * c * (2 * c ^ 2 - 1) := mul_pos (by linarith) h2
  have g := label_gap c hc.le
  have hn : 0 < -((c - 1) * (2 * c ^ 2 - 2 * c - 1)) / (4 * c * (2 * c ^ 2 - 1)) :=
    div_pos (by nlinarith [mul_pos (sub_pos.mpr hc) (neg_pos.mpr h)]) hd
  linarith

/-- Odds of the affine fraction of the paper's label v. -/
theorem label_odds (v a : ℝ) (ha : sinh a ≠ 0) (h : sinh a - sinh (v * a) ≠ 0) :
    odds (sinh (v * a) / sinh a) = sinh (v * a) / (sinh a - sinh (v * a)) := by
  unfold odds
  field_simp

/-- Buffer edges at fixed affine distances p < q inside a ray of affine
    length b. -/
theorem fixed_cr (p q b : ℝ) (hq : q ≠ 0) (hb : b - p ≠ 0) :
    cr 0 p q b = p / q * ((b - q) / (b - p)) := by
  unfold cr
  rw [sub_zero, sub_zero]
  field_simp

/-- That cross ratio stays below p / q. -/
theorem fixed_below (p q b : ℝ) (hp : 0 < p) (hpq : p < q) (hqb : q < b) :
    cr 0 p q b < p / q := by
  have hq : 0 < q := by linarith
  have hbp : 0 < b - p := by linarith
  rw [fixed_cr p q b hq.ne' hbp.ne']
  have h1 : (b - q) / (b - p) < 1 := by
    rw [div_lt_one hbp]
    linarith
  have hpq' : 0 < p / q := div_pos hp hq
  nlinarith

/-- It rises as the ray lengthens. With `fixed_below` this is the
    statement that the history saturates. -/
theorem fixed_mono (p q b b' : ℝ) (hp : 0 < p) (hpq : p < q) (hqb : q < b) (hbb : b < b') :
    cr 0 p q b < cr 0 p q b' := by
  have hq : 0 < q := by linarith
  have hbp : 0 < b - p := by linarith
  have hbp' : 0 < b' - p := by linarith
  rw [fixed_cr p q b hq.ne' hbp.ne', fixed_cr p q b' hq.ne' hbp'.ne']
  have h1 : (b - q) / (b - p) < (b' - q) / (b' - p) := by
    rw [div_lt_div_iff₀ hbp hbp']
    nlinarith
  exact mul_lt_mul_of_pos_left h1 (div_pos hp hq)

/-! ### Two rays -/

/-- ξ between a point of the right ray and a point of the left ray is
    1 + 2 (u / L)(u' / L), with u and u' their affine distances from the
    tip. -/
theorem xi_rays (x y a : ℝ) (hx : cos x ≠ 0) (hy : cos y ≠ 0) :
    xi (x - a) x (y - a) (-y) = 1 + 2 * (tan x * tan y) := by
  unfold xi
  rw [show x - a - (y - a) = x - y by ring, cos_sub, sin_neg, cos_neg, tan_eq_sin_div_cos,
    tan_eq_sin_div_cos]
  field_simp
  ring

/-- ξ - 1 in strip coordinates. With reflecting walls the two-point
    function of the scalar is a function of (ξ + 1) / (ξ - 1). -/
theorem xi_sub_one (τ₁ σ₁ τ₂ σ₂ : ℝ) (h₁ : cos σ₁ ≠ 0) (h₂ : cos σ₂ ≠ 0) :
    xi τ₁ σ₁ τ₂ σ₂ - 1 = (cos (τ₁ - τ₂) - cos (σ₁ - σ₂)) / (cos σ₁ * cos σ₂) := by
  unfold xi
  rw [cos_sub σ₁ σ₂, div_sub_one (mul_ne_zero h₁ h₂)]
  congr 1
  ring

/-- ξ + 1 in strip coordinates. -/
theorem xi_add_one (τ₁ σ₁ τ₂ σ₂ : ℝ) (h₁ : cos σ₁ ≠ 0) (h₂ : cos σ₂ ≠ 0) :
    xi τ₁ σ₁ τ₂ σ₂ + 1 = (cos (τ₁ - τ₂) + cos (σ₁ + σ₂)) / (cos σ₁ * cos σ₂) := by
  unfold xi
  rw [cos_add σ₁ σ₂, div_add_one (mul_ne_zero h₁ h₂)]
  congr 1
  ring

/-- **The circle and the line carry the same vacuum.** With z the tangent
    of half the angle, the kernel dz dz' / (z - z')² is the kernel of a
    circle of circumference 2π. Here α and β are the half angles. -/
theorem circle_kernel (α β : ℝ) (hα : cos α ≠ 0) (hβ : cos β ≠ 0) :
    1 / (2 * cos α ^ 2) * (1 / (2 * cos β ^ 2)) / (tan α - tan β) ^ 2 =
      1 / (4 * sin (α - β) ^ 2) := by
  have e : tan α - tan β = sin (α - β) / (cos α * cos β) := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, sin_sub, div_sub_div _ _ hα hβ]
  have k : 1 / (2 * cos α ^ 2) * (1 / (2 * cos β ^ 2)) * (cos α ^ 2 * cos β ^ 2) = 1 / 4 := by
    field_simp
    norm_num
  rw [e, div_pow, mul_pow, div_div_eq_mul_div, k, div_div]

/-- The argument (ξ + 1) / (ξ - 1) of the two-point function between the
    rays. -/
theorem propagator_arg (u v : ℝ) :
    (1 + 2 * (u * v) + 1) / (1 + 2 * (u * v) - 1) = (1 + u * v) / (u * v) := by
  have e1 : 1 + 2 * (u * v) + 1 = 2 * (1 + u * v) := by ring
  have e2 : 1 + 2 * (u * v) - 1 = 2 * (u * v) := by ring
  rw [e1, e2, mul_div_mul_left _ _ (two_ne_zero)]

/-- First derivative of log (1 + u v) in u. -/
theorem mixed_first (u v : ℝ) (h : 1 + u * v ≠ 0) :
    HasDerivAt (fun z : ℝ => log (1 + z * v)) (v / (1 + u * v)) u := by
  have h1 : HasDerivAt (fun z : ℝ => 1 + z * v) v u := by
    simpa using ((hasDerivAt_id' u).mul_const v).const_add 1
  exact h1.log h

/-- Its derivative in v is the correlation of the two currents,
    1 / (1 + u v)². -/
theorem mixed_second (u v : ℝ) (h : 1 + u * v ≠ 0) :
    HasDerivAt (fun z : ℝ => z / (1 + u * z)) (1 / (1 + u * v) ^ 2) v := by
  have hd : HasDerivAt (fun z : ℝ => 1 + u * z) u v := by
    simpa using ((hasDerivAt_id' v).const_mul u).const_add 1
  have hq := (hasDerivAt_id' v).div hd h
  have e : (1 : ℝ) / (1 + u * v) ^ 2 = (1 * (1 + u * v) - v * u) / (1 + u * v) ^ 2 := by
    congr 1
    ring
  rw [e]
  exact hq

/-- **The left ray is an interval of the right ray's line.** The
    correlation 1 / (1 + u v)² is the vacuum kernel between u and the
    point -1 / v, with the derivative 1 / v² of that map. -/
theorem image_kernel (u v : ℝ) (hv : v ≠ 0) :
    1 / v ^ 2 / (u - -1 / v) ^ 2 = 1 / (1 + u * v) ^ 2 := by
  have e : u - -1 / v = (1 + u * v) / v := by
    field_simp
    ring
  rw [e]
  field_simp

/-- **Cross ratio of a piece of each ray.** The piece (u₁, u₂) of the
    right ray and the piece (v₁, v₂) of the left ray. -/
theorem two_ray_cr (u₁ u₂ v₁ v₂ : ℝ) (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0) :
    cr (-1 / v₁) (-1 / v₂) u₁ u₂ =
      (u₂ - u₁) * (v₂ - v₁) / ((1 + u₁ * v₁) * (1 + u₂ * v₂)) := by
  unfold cr
  have e1 : -1 / v₂ - -1 / v₁ = (v₂ - v₁) / (v₁ * v₂) := by
    field_simp
    ring
  have e2 : u₁ - -1 / v₁ = (1 + u₁ * v₁) / v₁ := by
    field_simp
    ring
  have e3 : u₂ - -1 / v₂ = (1 + u₂ * v₂) / v₂ := by
    field_simp
    ring
  rw [e1, e2, e3]
  field_simp

/-- Cross ratio of the two whole rays, in the coordinate t = tan (σ_S / 2)
    of the circle on which the current lives. -/
theorem diamond_cr (t : ℝ) (ht : t ≠ 0) :
    cr (-t) t (1 / t) (-1 / t) = (2 * t / (1 + t ^ 2)) ^ 2 := by
  unfold cr
  have e1 : (t - -t) * (-1 / t - 1 / t) = -4 := by
    field_simp
    ring
  have e2 : (1 / t - -t) * (-1 / t - t) = -((1 + t ^ 2) ^ 2 / t ^ 2) := by
    field_simp
    ring
  rw [e1, e2, neg_div_neg_eq, div_div_eq_mul_div, div_pow]
  congr 1
  ring

/-- The half-angle form of the sine. -/
theorem sin_half (σ : ℝ) (h : cos (σ / 2) ≠ 0) :
    2 * tan (σ / 2) / (1 + tan (σ / 2) ^ 2) = sin σ := by
  have e : sin σ = 2 * sin (σ / 2) * cos (σ / 2) := by
    rw [← sin_two_mul]
    congr 1
    ring
  have p := sin_sq_add_cos_sq (σ / 2)
  have e2 : 1 + (sin (σ / 2) / cos (σ / 2)) ^ 2 = 1 / cos (σ / 2) ^ 2 := by
    field_simp
    linarith
  rw [e, tan_eq_sin_div_cos, e2]
  field_simp

/-! ### The reading as a cross ratio -/

theorem eta_range (s : ℝ) : 0 < eta s ∧ eta s < 1 := by
  unfold eta
  have h : 0 < exp (2 * s) := exp_pos _
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    linarith

/-- **The reading is half the logarithm of the odds of the cross ratio.** -/
theorem eta_odds (s : ℝ) : odds (eta s) = exp (2 * s) := by
  unfold odds eta
  have h : (1 + exp (2 * s) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The multiplier 1 + e^{2s} of the rule that pairs the two tips. -/
theorem eta_multiplier (s : ℝ) : 1 / (1 - eta s) = 1 + exp (2 * s) := by
  unfold eta
  have h : (1 + exp (2 * s) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem eta_strictMono : StrictMono eta := by
  intro s t h
  unfold eta
  have h1 : exp (2 * s) < exp (2 * t) := exp_lt_exp.mpr (by linarith)
  have hs : 0 < exp (2 * s) := exp_pos _
  have ht : 0 < exp (2 * t) := exp_pos _
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- A quantity that is a strictly increasing function of the cross ratio
    takes each value at one reading only. -/
theorem recover (F : ℝ → ℝ) (hF : StrictMono F) : Function.Injective (fun s => F (eta s)) :=
  (hF.comp eta_strictMono).injective

/-- Odds of the squared hyperbolic tangent. -/
theorem odds_tanh (a : ℝ) : odds (tanh a ^ 2) = sinh a ^ 2 := by
  have hc : cosh a ≠ 0 := (cosh_pos a).ne'
  have hsq : cosh a ^ 2 = sinh a ^ 2 + 1 := cosh_sq a
  have e : 1 - tanh a ^ 2 = 1 / cosh a ^ 2 := by
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    linarith
  unfold odds
  rw [e, tanh_eq_sinh_div_cosh]
  field_simp

/-- In terms of the proper width w = 2 a L, the cross ratio of the two
    rays is the squared hyperbolic tangent of a. -/
theorem eta_width (a s : ℝ) (h : sinh a = exp s) : eta s = tanh a ^ 2 := by
  have hc : cosh a ≠ 0 := (cosh_pos a).ne'
  have hsq : cosh a ^ 2 = sinh a ^ 2 + 1 := cosh_sq a
  have e : exp (2 * s) = sinh a ^ 2 := by
    rw [h, sq, ← exp_add]
    congr 1
    ring
  unfold eta
  rw [e, tanh_eq_sinh_div_cosh, div_pow, hsq, add_comm]

/-- The leading part of the mutual information of the two rays is one
    sixth of log (1 + e^{2s}). It grows at the rate 2 η. -/
theorem eta_rate (s : ℝ) :
    HasDerivAt (fun x : ℝ => log (1 + exp (2 * x))) (2 * eta s) s := by
  have hpos : (1 + exp (2 * s) : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by
    simpa using (hasDerivAt_id' s).const_mul 2
  have h3 := ((h1.exp).const_add 1).log hpos
  convert h3 using 1
  unfold eta
  ring

/-- That leading part lies between 2 s and 2 s + e^{-2s}. -/
theorem leading (s : ℝ) :
    2 * s < log (1 + exp (2 * s)) ∧ log (1 + exp (2 * s)) ≤ 2 * s + exp (-(2 * s)) := by
  have hp : 0 < exp (2 * s) := exp_pos _
  constructor
  · have h := log_lt_log hp (show exp (2 * s) < 1 + exp (2 * s) by linarith)
    rwa [log_exp] at h
  · have e : 1 + exp (2 * s) = exp (2 * s) * (1 + exp (-(2 * s))) := by
      rw [mul_add, mul_one, ← exp_add]
      simp
      ring
    have hq : 0 < 1 + exp (-(2 * s)) := by positivity
    rw [e, log_mul hp.ne' hq.ne', log_exp]
    have := log_le_sub_one_of_pos hq
    linarith

/-- The piece of the right ray inside a cut at affine distance u, taken
    with the whole left ray of affine length b, has cross ratio
    u b / (1 + u b). Its odds are u b. -/
theorem piece_odds (u b : ℝ) (h : 1 + u * b ≠ 0) : odds (u * b / (1 + u * b)) = u * b := by
  unfold odds
  field_simp
  ring

#print axioms lf_sub
#print axioms cr_lf
#print axioms cr_affine
#print axioms lf_deriv
#print axioms kernel_lf
#print axioms fraction_cr
#print axioms share_affine
#print axioms buffer
#print axioms buffer_exp
#print axioms mob_odds
#print axioms buffer_flow
#print axioms one_cut
#print axioms ruler
#print axioms ruler_cr
#print axioms label_cr
#print axioms label_gap
#print axioms label_below
#print axioms label_above
#print axioms label_odds
#print axioms fixed_cr
#print axioms fixed_below
#print axioms fixed_mono
#print axioms xi_rays
#print axioms xi_sub_one
#print axioms xi_add_one
#print axioms circle_kernel
#print axioms propagator_arg
#print axioms mixed_first
#print axioms mixed_second
#print axioms image_kernel
#print axioms two_ray_cr
#print axioms diamond_cr
#print axioms sin_half
#print axioms eta_range
#print axioms eta_odds
#print axioms eta_multiplier
#print axioms eta_strictMono
#print axioms recover
#print axioms odds_tanh
#print axioms eta_width
#print axioms eta_rate
#print axioms leading
#print axioms piece_odds
end Field
