import RadialWitness

/-!
# Independent first-variation check for the sign witness

Take an arbitrary direction in all six canonical fields and their
relevant x derivatives. Differentiate the original second-order
density in that direction, before doing any integration by parts.
The resulting Euler derivatives agree with those used in the bracket.
-/
noncomputable section
namespace Radial.Witness
open Gradient Polymer Real MeasureTheory

/-- Local fields and ordinary derivatives in the original x coordinate. -/
structure Raw where
  r : ℝ
  p : ℝ
  k : ℝ
  b : ℝ
  f : ℝ
  t : ℝ
  rx : ℝ
  bx : ℝ
  fx : ℝ
  rxx : ℝ

/-- Original density per dx at λ=1. No boundary current has been removed. -/
def bare (σ : ℝ) (y : Raw) : ℝ :=
  -y.b * (1 + sin y.k ^ 2) / (2 * y.r) +
  y.p * g y.k * (1 + (y.r * y.rx / y.b) ^ 2) +
  c y.k * (3 * y.r * y.rx ^ 2 / (2 * y.b) + y.r ^ 2 * (y.rxx * y.b - y.rx * y.bx) / y.b ^ 2 +
    y.t ^ 2 / (2 * y.r * y.b) + y.r ^ 3 * y.fx ^ 2 / (2 * y.b)) +
  y.r * y.b * V y.f + σ * g y.k * y.r ^ 2 * y.rx * y.t * y.fx / y.b ^ 2

/-- The unused derivative slots can be filled arbitrarily. -/
def normalized (y : Raw) (v : ℝ) : Jet :=
  ⟨y.p / y.b, y.t / y.b, y.rx / y.b, v, y.fx / y.b, 0, 0,
    (y.rxx * y.b - y.rx * y.bx) / y.b ^ 3, 0⟩

theorem bare_eq (σ : ℝ) (y : Raw) (v : ℝ) (hr : y.r ≠ 0) (hb : y.b ≠ 0) :
    bare σ y = y.b * H (periodic y.r 1 y.k (V y.f) (3 * g y.f) 0) σ (normalized y v) := by
  simp only [bare, H, normalized, periodic, one_mul, div_one, factor, g, c]
  field_simp

def line (x d e : ℝ) : ℝ := x + e * d

theorem line_deriv (x d : ℝ) : HasDerivAt (line x d) d 0 := by
  simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const d).const_add x

/-- Straight-line variation of the six fields and their needed derivatives. -/
def perturbed (x : ℝ) (z : Raw) (e : ℝ) : Raw :=
  ⟨line 1 z.r e, line 0 z.p e, line x z.k e, line 1 z.b e,
   line x z.f e, line (-1) z.t e, line 0 z.rx e, line 0 z.bx e, line 1 z.fx e, line 0 z.rxx e⟩

theorem background (σ x : ℝ) (z : Raw) :
    bare σ (perturbed x z 0) = 0 ∧ normalized (perturbed x z 0) 1 = jet := by
  rw [bare_eq σ _ 1 (by simp [perturbed, line]) (by simp [perturbed, line])]
  simpa [perturbed, line, jet, normalized, model] using (constraint σ x).2

def first (σ x : ℝ) (z : Raw) : ℝ :=
  (1 + sin x ^ 2) * z.r - σ * g x * z.rx + c x * z.rxx +
  g x * z.p - 3 * g x * z.k - 2 * c x * z.b + 3 * g x * z.f +
  c x * z.fx - c x * z.t

/-- The first variation is an actual directional derivative of the original
density at each point. In particular δr′ has a contribution even though r′=0. -/
theorem direct_variation (σ x : ℝ) (z : Raw) :
    HasDerivAt (fun e => bare σ (perturbed x z e)) (first σ x z) 0 := by
  have hr := line_deriv 1 z.r
  have hp := line_deriv 0 z.p
  have hk := line_deriv x z.k
  have hb := line_deriv 1 z.b
  have ht := line_deriv (-1) z.t
  have hu := line_deriv 0 z.rx
  have hb' := line_deriv 0 z.bx
  have hw := line_deriv 1 z.fx
  have hu' := line_deriv 0 z.rxx
  have hV := (dV _).comp 0 (line_deriv x z.f)
  have hc := (dc _).comp 0 hk
  have hg := (dg _).comp 0 hk
  have hF := ((hasDerivAt_sin _).comp 0 hk).fun_pow 2
  have h₁ := (hb.neg.fun_mul (hF.const_add 1)).div (hr.const_mul 2) (by norm_num [line])
  have h₂ := (hp.fun_mul hg).fun_mul
    ((((hr.fun_mul hu).div hb (by simp [line])).fun_pow 2).const_add 1)
  have h₃ := ((hr.const_mul 3).fun_mul (hu.fun_pow 2)).div (hb.const_mul 2) (by norm_num [line])
  have h₄ := ((hr.fun_pow 2).fun_mul ((hu'.fun_mul hb).sub (hu.fun_mul hb'))).div
    (hb.fun_pow 2) (by simp [line])
  have h₅ := (ht.fun_pow 2).div ((hr.const_mul 2).fun_mul hb) (by norm_num [line])
  have h₆ := ((hr.fun_pow 3).fun_mul (hw.fun_pow 2)).div (hb.const_mul 2) (by norm_num [line])
  have h₇ := hc.fun_mul (((h₃.add h₄).add h₅).add h₆)
  have h₈ := (hr.fun_mul hb).fun_mul hV
  have h₉ := (((((hg.const_mul σ).fun_mul (hr.fun_pow 2)).fun_mul hu).fun_mul ht).fun_mul hw).div
    (hb.fun_pow 2) (by simp [line])
  convert ((((h₁.add h₂).add h₇).add h₈).add h₉) using 1
  norm_num [line, first, Function.comp, c, g, V]
  linear_combination -(z.r + z.b) * sin_sq_add_cos_sq x

/-- Derivatives of Lg, Lc and the second derivative of Lc. -/
def Lg1 (x : ℝ) (L : Lapse) := L.d * g x + L.n * (2 * c x - 1)
def Lc1 (x : ℝ) (L : Lapse) := L.d * c x - 2 * L.n * g x
def Lc2 (x : ℝ) (L : Lapse) := L.dd * c x - 4 * L.d * g x - 2 * L.n * (2 * c x - 1)

/-- Euler derivatives obtained directly from the first variation. -/
def euler (σ x : ℝ) (L : Lapse) : Grad where
  r := L.n * (1 + sin x ^ 2) + σ * Lg1 x L + Lc2 x L
  p := L.n * g x
  k := -3 * L.n * g x
  b := -2 * L.n * c x
  f := 3 * L.n * g x - Lc1 x L
  t := -L.n * c x

theorem derivative_agrees (σ x : ℝ) (L : Lapse) :
    grad (field σ x) jet L = euler σ x L := by
  simp [grad, field, data, model, periodic, jet, h, Q, factor, lDot, euler,
    Lg1, Lc1, Lc2, g, c, V]
  repeat' first | constructor | ring1 | linear_combination L.n * sin_sq_add_cos_sq x

def vector (z : Raw) : Variation := ⟨z.r,z.p,z.k,z.b,z.f,z.t,z.rx,0,z.fx⟩

def green (σ x : ℝ) (L : Lapse) (z : Raw) : ℝ :=
  (-σ * L.n * g x - Lc1 x L) * z.r + L.n * c x * z.rx + L.n * c x * z.f

def Direction (z : ℝ → Raw) : Prop := ∀ x,
  HasDerivAt (fun y => (z y).r) (z x).rx x ∧
  HasDerivAt (fun y => (z y).rx) (z x).rxx x ∧
  HasDerivAt (fun y => (z y).f) (z x).fx x ∧
  HasDerivAt (fun y => (z y).b) (z x).bx x

/-- The discrepancy between the actual first variation and the canonical
gradient paired with the variation is exactly the derivative of a current. -/
theorem spatial_derivative (σ : ℝ) {L : ℝ → Lapse} (hl : Realizes L)
    {z : ℝ → Raw} (hz : Direction z) (x : ℝ) :
    HasDerivAt (fun y => green σ y (L y) (z y))
      ((L x).n * first σ x (z x) - (grad (field σ x) jet (L x)).pair (vector (z x))) x := by
  have hn := (hl x).1
  have hd := (hl x).2
  have hc : HasDerivAt (fun y => Lc1 y (L y)) (Lc2 x (L x)) x := by
    convert (hd.fun_mul (dc x)).sub ((hn.const_mul 2).fun_mul (dg x)) using 1
    unfold Lc2
    ring
  have h₁ := (((hn.const_mul (-σ)).fun_mul (dg x)).sub hc).fun_mul (hz x).1
  have h₂ := (hn.fun_mul (dc x)).fun_mul (hz x).2.1
  have h₃ := (hn.fun_mul (dc x)).fun_mul (hz x).2.2.1
  rw [derivative_agrees]
  convert (h₁.add h₂).add h₃ using 1
  simp only [first, euler, Grad.pair, vector, Lc1, Lc2, Lg1, Pi.sub_apply]
  ring

/-- With both L and L′ zero at the ends the integral of the directional
derivative equals the integral of the Euler pairing. -/
theorem integrated_variation (σ : ℝ) {L : ℝ → Lapse} (hl : Realizes L)
    (ends : ∀ x, x = lo ∨ x = hi → (L x).n = 0 ∧ (L x).d = 0)
    {z : ℝ → Raw} (hz : Direction z)
    (hi₁ : IntervalIntegrable (fun x => (L x).n * first σ x (z x)) volume lo hi)
    (hi₂ : IntervalIntegrable
      (fun x => (grad (field σ x) jet (L x)).pair (vector (z x))) volume lo hi) :
    (∫ x in lo..hi, (L x).n * first σ x (z x)) =
      ∫ x in lo..hi, (grad (field σ x) jet (L x)).pair (vector (z x)) := by
  have zero (x : ℝ) (hx : x = lo ∨ x = hi) : green σ x (L x) (z x) = 0 := by
    obtain ⟨h₁,h₂⟩ := ends x hx
    simp [green, Lc1, h₁, h₂]
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub hi₁ hi₂]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => spatial_derivative σ hl hz x) (hi₁.sub hi₂)]
  rw [zero hi (.inr rfl), zero lo (.inl rfl), sub_zero]

#print axioms bare_eq
#print axioms background
#print axioms direct_variation
#print axioms derivative_agrees
#print axioms integrated_variation

end Radial.Witness
