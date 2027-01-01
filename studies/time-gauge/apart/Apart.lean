import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/- Facts behind the test that separates the entanglement of the two rays
   from the dilaton. Two changes of the state are used. A wave adds a
   number to each observable. A relabelling of the line carries the lowest
   state to a squeezed one. This file proves that a wave leaves every
   covariance alone and adds energy, the identities that give the energy
   of a relabelled state and tie it to the entropy of an interval, the two
   families of relabellings used in the tables, and that added energy
   raises the dilaton between fixed end values. No field, state or entropy
   is defined here. The numbers are in numerics.py. -/
namespace Apart
open Real

/-! ### A wave: every observable shifted by a number -/

section wave
variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- Covariance of two observables. The state is a linear map that gives 1 on the unit. -/
def cov (ω : A →ₗ[K] K) (x y : A) : K := ω (x * y) - ω x * ω y

theorem shifted_product (x y : A) (c d : K) :
    (x + c • (1 : A)) * (y + d • (1 : A)) = x * y + d • x + c • y + (c * d) • (1 : A) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

/-- Adding a number to each observable leaves the covariance alone. -/
theorem cov_shift (ω : A →ₗ[K] K) (h1 : ω 1 = 1) (x y : A) (c d : K) :
    cov ω (x + c • (1 : A)) (y + d • (1 : A)) = cov ω x y := by
  unfold cov
  rw [shifted_product]
  simp only [map_add, map_smul, smul_eq_mul, h1]
  ring

/-- The mean square picks up the cross term and the square of the shift. -/
theorem energy_shift (ω : A →ₗ[K] K) (h1 : ω 1 = 1) (x : A) (c : K) :
    ω ((x + c • (1 : A)) * (x + c • (1 : A))) = ω (x * x) + 2 * c * ω x + c ^ 2 := by
  rw [shifted_product]
  simp only [map_add, map_smul, smul_eq_mul, h1]
  ring

end wave

/-- For an observable with mean zero a shift that is not zero raises the mean square. -/
theorem energy_rise {A : Type*} [Ring A] [Algebra ℝ A] (ω : A →ₗ[ℝ] ℝ) (h1 : ω 1 = 1)
    (x : A) (c : ℝ) (h0 : ω x = 0) (hc : c ≠ 0) :
    ω (x * x) < ω ((x + c • (1 : A)) * (x + c • (1 : A))) := by
  rw [energy_shift ω h1, h0]
  have : 0 < c ^ 2 := by positivity
  linarith

/-- If the two waves differ by twice the difference of the squeezed energies, the totals agree. -/
theorem same_stress (e₁ e₂ d₁ d₂ : ℝ) (h : d₂ ^ 2 = d₁ ^ 2 + 2 * (e₁ - e₂)) :
    e₁ + d₁ ^ 2 / 2 = e₂ + d₂ ^ 2 / 2 := by
  rw [h]
  ring

/-! ### The Schwarzian and the energy of a relabelled state -/

/-- The Schwarzian derivative, from the first three derivatives at a point. -/
noncomputable def sch (f1 f2 f3 : ℝ) : ℝ := f3 / f1 - 3 / 2 * (f2 / f1) ^ 2

/-- A linear fractional map has none. Its derivatives at `x` are the three arguments. -/
theorem sch_lf (α β γ δ x : ℝ) (hx : γ * x + δ ≠ 0) :
    sch ((α * δ - β * γ) / (γ * x + δ) ^ 2) (-2 * γ * (α * δ - β * γ) / (γ * x + δ) ^ 3)
      (6 * γ ^ 2 * (α * δ - β * γ) / (γ * x + δ) ^ 4) = 0 := by
  unfold sch
  field_simp
  ring

/-- The chain rule: the arguments on the left are the derivatives of `g ∘ F`. -/
theorem sch_comp (g1 g2 g3 F1 F2 F3 : ℝ) (hg : g1 ≠ 0) (hF : F1 ≠ 0) :
    sch (g1 * F1) (g2 * F1 ^ 2 + g1 * F2) (g3 * F1 ^ 3 + 3 * g2 * F1 * F2 + g1 * F3)
      = sch g1 g2 g3 * F1 ^ 2 + sch F1 F2 F3 := by
  unfold sch
  field_simp
  ring

/-- The tangent of half the angle has Schwarzian one half. Here `t` is that tangent. -/
theorem sch_half_tan (t : ℝ) :
    sch ((1 + t ^ 2) / 2) (t * (1 + t ^ 2) / 2) ((1 + t ^ 2) * (1 + 3 * t ^ 2) / 4) = 1 / 2 := by
  have h : 1 + t ^ 2 ≠ 0 := by positivity
  unfold sch
  field_simp
  ring

/-- Energy density of the state relabelled by `F`, above the lowest state, on the circle. -/
noncomputable def excess (F1 F2 F3 : ℝ) : ℝ := (1 / 2 - F1 ^ 2 / 2 - sch F1 F2 F3) / 12

/-- The same number through `f = tan (F / 2)`: one twelfth of one half minus its Schwarzian. -/
theorem excess_eq (t F1 F2 F3 : ℝ) (hF : F1 ≠ 0) :
    (1 / 2 - sch ((1 + t ^ 2) / 2 * F1) (t * (1 + t ^ 2) / 2 * F1 ^ 2 + (1 + t ^ 2) / 2 * F2)
      ((1 + t ^ 2) * (1 + 3 * t ^ 2) / 4 * F1 ^ 3 + 3 * (t * (1 + t ^ 2) / 2) * F1 * F2
        + (1 + t ^ 2) / 2 * F3)) / 12 = excess F1 F2 F3 := by
  have h : (1 + t ^ 2) / 2 ≠ 0 := by positivity
  rw [sch_comp _ _ _ _ _ _ h hF, sch_half_tan]
  unfold excess
  ring

/-- No relabelling, no energy. -/
theorem excess_vacuum : excess 1 0 0 = 0 := by
  unfold excess sch
  norm_num

/-- Point splitting on the first three derivatives. With `P h = f (x + h) - f x` cut off
    after the cubic term, `f' x * P' h * h ^ 2 - P h ^ 2` starts at `h ^ 4`. -/
theorem split (f1 f2 f3 h : ℝ) (hf : f1 ≠ 0) :
    f1 * (f1 + f2 * h + f3 * h ^ 2 / 2) * h ^ 2 - (f1 * h + f2 * h ^ 2 / 2 + f3 * h ^ 3 / 6) ^ 2
      = (f1 ^ 2 * sch f1 f2 f3 / 6 - f2 * f3 / 6 * h - f3 ^ 2 / 36 * h ^ 2) * h ^ 4 := by
  unfold sch
  field_simp
  ring

/-- Its leading coefficient over `f' x ^ 2` is one sixth of the Schwarzian. -/
theorem split_value (f1 f2 f3 : ℝ) (hf : f1 ≠ 0) :
    (f1 ^ 2 * sch f1 f2 f3 / 6 - f2 * f3 / 6 * 0 - f3 ^ 2 / 36 * 0 ^ 2) / f1 ^ 2
      = sch f1 f2 f3 / 6 := by
  field_simp
  ring

/-! ### The entropy of an interval, moved at one end -/

/-- With `D = f u - f v`, the first bracket is the second derivative in `u` of
    `log ((f u - f v) ^ 2 / (f' u * f' v))` and the second is its first derivative. -/
theorem endpoint (D f1 f2 f3 : ℝ) (hD : D ≠ 0) (hf : f1 ≠ 0) :
    (2 * f2 / D - 2 * f1 ^ 2 / D ^ 2 - f3 / f1 + (f2 / f1) ^ 2)
      + (2 * f1 / D - f2 / f1) ^ 2 / 2 = -sch f1 f2 f3 := by
  unfold sch
  field_simp
  ring

/-- The first derivative, with `c = f v` and `k = f' v`. -/
theorem endpoint_first (f f1 : ℝ → ℝ) (c k u f2 : ℝ) (h0 : HasDerivAt f (f1 u) u)
    (h1 : HasDerivAt f1 f2 u) (hD : f u - c ≠ 0) (hf : f1 u ≠ 0) (hk : k ≠ 0) :
    HasDerivAt (fun x => Real.log ((f x - c) ^ 2 / (f1 x * k)))
      (2 * f1 u / (f u - c) - f2 / f1 u) u := by
  have a : HasDerivAt (fun x => (f x - c) ^ 2) (2 * (f u - c) * f1 u) u := by
    have := (h0.sub_const c).pow 2
    convert this using 1
    simp
  have b : HasDerivAt (fun x => f1 x * k) (f2 * k) u := h1.mul_const k
  have hden : f1 u * k ≠ 0 := mul_ne_zero hf hk
  have q : HasDerivAt (fun x => (f x - c) ^ 2 / (f1 x * k))
      ((2 * (f u - c) * f1 u * (f1 u * k) - (f u - c) ^ 2 * (f2 * k)) / (f1 u * k) ^ 2) u :=
    a.div b hden
  have e := q.log (div_ne_zero (pow_ne_zero 2 hD) hden)
  convert e using 1
  field_simp

/-- The second derivative. -/
theorem endpoint_second (f f1 f2 : ℝ → ℝ) (c u f3 : ℝ) (h0 : HasDerivAt f (f1 u) u)
    (h1 : HasDerivAt f1 (f2 u) u) (h2 : HasDerivAt f2 f3 u) (hD : f u - c ≠ 0) (hf : f1 u ≠ 0) :
    HasDerivAt (fun x => 2 * f1 x / (f x - c) - f2 x / f1 x)
      (2 * f2 u / (f u - c) - 2 * f1 u ^ 2 / (f u - c) ^ 2 - f3 / f1 u + (f2 u / f1 u) ^ 2) u := by
  have e := ((h1.const_mul 2).div (h0.sub_const c) hD).sub (h2.div h1 hf)
  convert e using 1
  field_simp
  ring

/-- With the entropy one twelfth of that logarithm, the energy of the relabelled state is
    one twenty-fourth plus the second derivative plus six times the square of the first. -/
theorem entropy_stress (D f1 f2 f3 : ℝ) (hD : D ≠ 0) (hf : f1 ≠ 0) :
    (1 / 2 - sch f1 f2 f3) / 12 = 1 / 24
      + (2 * f2 / D - 2 * f1 ^ 2 / D ^ 2 - f3 / f1 + (f2 / f1) ^ 2) / 12
      + 6 * ((2 * f1 / D - f2 / f1) / 12) ^ 2 := by
  linear_combination (-1 / 12 : ℝ) * endpoint D f1 f2 f3 hD hf

/-! ### A family with the same energy everywhere -/

theorem sin_mul_deriv (k θ : ℝ) : HasDerivAt (fun x => sin (k * x)) (k * cos (k * θ)) θ := by
  have := (Real.hasDerivAt_sin (k * θ)).comp θ ((hasDerivAt_id θ).const_mul k)
  simpa [mul_comm] using this

theorem cos_mul_deriv (k θ : ℝ) : HasDerivAt (fun x => cos (k * x)) (-(k * sin (k * θ))) θ := by
  have := (Real.hasDerivAt_cos (k * θ)).comp θ ((hasDerivAt_id θ).const_mul k)
  simpa [mul_comm] using this

/-- The relabelling `θ + a sin 2θ + b sin 4θ` and its first three derivatives. -/
theorem wiggle_deriv (a b θ : ℝ) :
    HasDerivAt (fun x => x + a * sin (2 * x) + b * sin (4 * x))
      (1 + 2 * a * cos (2 * θ) + 4 * b * cos (4 * θ)) θ
    ∧ HasDerivAt (fun x => 1 + 2 * a * cos (2 * x) + 4 * b * cos (4 * x))
      (-4 * a * sin (2 * θ) - 16 * b * sin (4 * θ)) θ
    ∧ HasDerivAt (fun x => -4 * a * sin (2 * x) - 16 * b * sin (4 * x))
      (-8 * a * cos (2 * θ) - 64 * b * cos (4 * θ)) θ := by
  refine ⟨?_, ?_, ?_⟩
  · have e := ((hasDerivAt_id θ).add ((sin_mul_deriv 2 θ).const_mul a)).add
      ((sin_mul_deriv 4 θ).const_mul b)
    convert e using 1
    ring
  · have e := ((hasDerivAt_const θ (1 : ℝ)).add ((cos_mul_deriv 2 θ).const_mul (2 * a))).add
      ((cos_mul_deriv 4 θ).const_mul (4 * b))
    convert e using 1
    ring
  · have e := ((sin_mul_deriv 2 θ).const_mul (-4 * a)).sub ((sin_mul_deriv 4 θ).const_mul (16 * b))
    convert e using 1
    ring

/-- It is odd and commutes with the half turn, so it keeps the two rays opposite and centred. -/
theorem wiggle_sym (a b θ : ℝ) :
    -θ + a * sin (2 * -θ) + b * sin (4 * -θ) = -(θ + a * sin (2 * θ) + b * sin (4 * θ))
    ∧ (θ + π) + a * sin (2 * (θ + π)) + b * sin (4 * (θ + π))
      = (θ + a * sin (2 * θ) + b * sin (4 * θ)) + π := by
  constructor
  · rw [show 2 * -θ = -(2 * θ) by ring, show 4 * -θ = -(4 * θ) by ring, sin_neg, sin_neg]
    ring
  · rw [show 2 * (θ + π) = 2 * θ + 2 * π by ring,
      show 4 * (θ + π) = 4 * θ + (2 : ℕ) * (2 * π) by push_cast; ring,
      sin_add_two_pi, sin_add_nat_mul_two_pi]
    ring

/-- With `b` and `a` set by the slope `p` at the centre, the energy vanishes at the centre
    of each ray. The three arguments are the derivatives of the relabelling there. -/
theorem tuned_zero (p : ℝ) (hp : p ≠ 0) :
    1 + 2 * ((p - 1) / 2 - 2 * ((p - 1) * (p ^ 2 + p - 8) / 96))
        + 4 * ((p - 1) * (p ^ 2 + p - 8) / 96) = p
    ∧ excess p 0 (-8 * ((p - 1) / 2 - 2 * ((p - 1) * (p ^ 2 + p - 8) / 96))
        - 64 * ((p - 1) * (p ^ 2 + p - 8) / 96)) = 0 := by
  constructor
  · ring
  · unfold excess sch
    field_simp
    ring

/-! ### A family that offsets the reading -/

/-- The relabelling that multiplies the tangent of the angle by `lam`. -/
theorem dilation_deriv (lam θ : ℝ) (h : cos θ ≠ 0) :
    HasDerivAt (fun x => arctan (lam * tan x))
      (lam * (1 + tan θ ^ 2) / (1 + lam ^ 2 * tan θ ^ 2)) θ := by
  have e := (Real.hasDerivAt_arctan (lam * tan θ)).comp θ ((Real.hasDerivAt_tan h).const_mul lam)
  have hpos : 1 + lam ^ 2 * tan θ ^ 2 ≠ 0 := by positivity
  have ht : 1 / cos θ ^ 2 = 1 + tan θ ^ 2 := by
    rw [tan_eq_sin_div_cos, div_pow]
    field_simp
    linarith [sin_sq_add_cos_sq θ]
  convert e using 1
  rw [ht, mul_pow]
  field_simp

/-- Its energy is one eighth of the square of its slope minus one. With `t` the tangent of
    the angle, the three arguments are its first three derivatives in the angle. -/
theorem dilation_excess (lam t : ℝ) (hl : lam ≠ 0) :
    excess (lam * (1 + t ^ 2) / (1 + lam ^ 2 * t ^ 2))
        (2 * lam * (1 - lam ^ 2) * t * (1 + t ^ 2) / (1 + lam ^ 2 * t ^ 2) ^ 2)
        (2 * lam * (1 - lam ^ 2) * (1 + t ^ 2)
          * ((1 + 3 * t ^ 2) * (1 + lam ^ 2 * t ^ 2) - 4 * lam ^ 2 * t ^ 2 * (1 + t ^ 2))
          / (1 + lam ^ 2 * t ^ 2) ^ 3)
      = ((lam * (1 + t ^ 2) / (1 + lam ^ 2 * t ^ 2)) ^ 2 - 1) / 8 := by
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  have h2 : 1 + lam ^ 2 * t ^ 2 ≠ 0 := by positivity
  unfold excess sch
  field_simp
  ring

/-- It multiplies the odds of the cross ratio of the two rays by `lam ^ 2`. -/
theorem offset (lam σ σ' : ℝ) (h : cos σ ≠ 0) (h' : cos σ' ≠ 0) (hF : tan σ' = lam * tan σ) :
    sin σ' ^ 2 / (1 - sin σ' ^ 2) = lam ^ 2 * (sin σ ^ 2 / (1 - sin σ ^ 2)) := by
  have e : ∀ x : ℝ, cos x ≠ 0 → sin x ^ 2 / (1 - sin x ^ 2) = tan x ^ 2 := by
    intro x hx
    rw [tan_eq_sin_div_cos, div_pow]
    congr 1
    have := sin_sq_add_cos_sq x
    linarith
  rw [e σ h, e σ' h', hF]
  ring

/-- Those odds are `exp (2 s)`, so the reading moves by `log lam`. -/
theorem reading_offset (lam s : ℝ) (hl : 0 < lam) :
    exp (2 * (s + Real.log lam)) = lam ^ 2 * exp (2 * s) := by
  rw [show 2 * (s + Real.log lam) = 2 * s + Real.log lam + Real.log lam by ring, exp_add, exp_add,
    exp_log hl]
  ring

/-- An increasing relabelling keeps the order of the readings and nothing else. -/
theorem order_kept (I g : ℝ → ℝ) (hI : StrictMono I) (hg : StrictMono g) :
    StrictMono (fun s => I (g s)) := hI.comp hg

/-! ### Added energy raises the dilaton between fixed end values -/

/-- The kernel of the response at fraction `q` to energy at fraction `x`. -/
theorem kernel_nonneg (q x : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ min q x - q * x := by
  rcases le_total q x with h | h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

theorem kernel_pos (q x : ℝ) (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) (hx1 : x < 1) :
    0 < min q x - q * x := by
  rcases le_total q x with h | h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

/-- A change of the dilaton that vanishes at both ends and has second derivative
    minus an energy that is nowhere negative is nowhere negative. -/
theorem rise (D : ℝ → ℝ) (hc : ContinuousOn D (Set.Icc 0 1))
    (hd : DifferentiableOn ℝ D (Set.Ioo 0 1))
    (hdd : DifferentiableOn ℝ (deriv D) (Set.Ioo 0 1))
    (hneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv^[2] D x ≤ 0) (h0 : D 0 = 0) (h1 : D 1 = 0)
    (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ D q := by
  have hcc : ConcaveOn ℝ (Set.Icc 0 1) D :=
    concaveOn_of_deriv2_nonpos (convex_Icc 0 1) hc (by simpa [interior_Icc] using hd)
      (by simpa [interior_Icc] using hdd) (by simpa [interior_Icc] using hneg)
  have e := hcc.2 (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    (sub_nonneg.2 hq.2) hq.1 (by ring)
  simpa [h0, h1] using e

#print axioms shifted_product
#print axioms cov_shift
#print axioms energy_shift
#print axioms energy_rise
#print axioms same_stress
#print axioms sch_lf
#print axioms sch_comp
#print axioms sch_half_tan
#print axioms excess_eq
#print axioms excess_vacuum
#print axioms split
#print axioms split_value
#print axioms endpoint
#print axioms endpoint_first
#print axioms endpoint_second
#print axioms entropy_stress
#print axioms sin_mul_deriv
#print axioms cos_mul_deriv
#print axioms wiggle_deriv
#print axioms wiggle_sym
#print axioms tuned_zero
#print axioms dilation_deriv
#print axioms dilation_excess
#print axioms offset
#print axioms reading_offset
#print axioms order_kept
#print axioms kernel_nonneg
#print axioms kernel_pos
#print axioms rise
end Apart
