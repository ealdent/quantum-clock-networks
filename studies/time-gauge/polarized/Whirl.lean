import Twisted
import Parted

/- **The geometry away from the axis for the state with both polarizations.** For each event with the distance `ρ` and the time `τ` there are two points `a` and `b` inside the unit disc, one for each of the two lengths `α` and `α + 2 ν`. The metric at the event is written down with them. It is the least value of the averages over the circle, because the metric on the circle splits, and the two factors are given here. -/
namespace Whirl
open Pulses Least Offaxis Parted Twisted
open Filter Topology MeasureTheory Asymptotics
open scoped ComplexConjugate Matrix

section place
variable {A ρ : ℝ} (A0 : 0 < A) (ρ0 : 0 < ρ) (τ : ℝ)

/-- The point inside the disc for the length `A`. -/
noncomputable abbrev eye (A ρ τ : ℝ) : ℂ := Pulses.spot (A : ℂ) ρ τ

include A0

theorem eye_small : ‖eye A ρ τ‖ < 1 := spot_small (by simpa using A0) ρ τ

/-- The point is one of the two solutions of a quadratic equation. -/
theorem eye_square : ρ * (eye A ρ τ ^ 2 + 1) = 2 * Complex.I * (A + τ * Complex.I) * eye A ρ τ := by
  have h : 0 < (A : ℂ).re := by simpa using A0
  have n := sum_ne h ρ τ
  have sq := Pulses.root_sq (ζ := (A : ℂ)) ρ τ
  have sp : eye A ρ τ * (A + τ * Complex.I + Pulses.root A ρ τ) = -(ρ * Complex.I) := div_mul_cancel₀ _ n
  have y : eye A ρ τ * (ρ * Complex.I) = Pulses.root A ρ τ - (A + τ * Complex.I) := by
    refine mul_right_cancel₀ n ?_
    calc _ = eye A ρ τ * (A + τ * Complex.I + Pulses.root A ρ τ) * (ρ * Complex.I) := by ring
      _ = -(ρ ^ 2 * (Complex.I * Complex.I)) := by rw [sp]; ring
      _ = _ := by rw [Complex.I_mul_I]; linear_combination -sq
  linear_combination -(Complex.I : ℂ) * sp - Complex.I * eye A ρ τ * y + (ρ * (1 + eye A ρ τ ^ 2) : ℂ) * Complex.I_sq

include ρ0

theorem eye_ne : eye A ρ τ ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr ρ0.ne') Complex.I_ne_zero)) (sum_ne (by simpa using A0) ρ τ)

theorem eye_pos : 0 < ‖eye A ρ τ‖ := norm_pos_iff.mpr (eye_ne A0 ρ0 τ)

omit ρ0 in
/-- The two parts of the point. -/
theorem eye_parts : ρ * (1 + ‖eye A ρ τ‖ ^ 2) * (eye A ρ τ).re = -2 * τ * ‖eye A ρ τ‖ ^ 2 ∧ ρ * (1 - ‖eye A ρ τ‖ ^ 2) * (eye A ρ τ).im = -2 * A * ‖eye A ρ τ‖ ^ 2 := by
  have h := eye_square (ρ := ρ) A0 τ
  set u := eye A ρ τ
  have n : u * conj u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have k : ρ * (((‖u‖ ^ 2 : ℝ) : ℂ) * u + conj u) = 2 * Complex.I * (A + τ * Complex.I) * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← n]
    linear_combination conj u * h
  have x := congrArg Complex.re k
  have y := congrArg Complex.im k
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat] at x y
  constructor <;> linarith

/-- The two parts and the size. -/
theorem eye_size : A ^ 2 = (1 - ‖eye A ρ τ‖ ^ 2) ^ 2 * (ρ ^ 2 / (4 * ‖eye A ρ τ‖ ^ 2) - τ ^ 2 / (1 + ‖eye A ρ τ‖ ^ 2) ^ 2) := by
  obtain ⟨x, y⟩ := eye_parts (ρ := ρ) A0 τ
  have s0 := eye_pos A0 ρ0 τ
  have s1 := eye_small (ρ := ρ) A0 τ
  have n : ‖eye A ρ τ‖ ^ 2 = (eye A ρ τ).re ^ 2 + (eye A ρ τ).im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  set u := eye A ρ τ
  set s := ‖u‖
  have p1 : 0 < 1 - s ^ 2 := by nlinarith
  have p2 : 0 < 1 + s ^ 2 := by positivity
  have ex : u.re = -2 * τ * s ^ 2 / (ρ * (1 + s ^ 2)) := by rw [eq_div_iff (by positivity)]; linarith
  have ey : u.im = -2 * A * s ^ 2 / (ρ * (1 - s ^ 2)) := by rw [eq_div_iff (by positivity)]; linarith
  rw [ex, ey] at n
  field_simp at n ⊢
  linear_combination -n
end place

variable {α ν ρ : ℝ}

/-- The two numbers in the metric at an event. -/
noncomputable def level (α ν ρ τ : ℝ) : ℝ := (1 + ‖eye (α + 2 * ν) ρ τ‖ ^ 2) * ‖eye α ρ τ‖ / (‖eye (α + 2 * ν) ρ τ‖ * (1 + ‖eye α ρ τ‖ ^ 2))
noncomputable def tilt (α ν ρ τ : ℝ) : ℂ := 2 * Complex.I * force α ν * ‖eye α ρ τ‖ * ‖eye (α + 2 * ν) ρ τ‖ / (ρ * (conj (eye (α + 2 * ν) ρ τ) - ‖eye α ρ τ‖ ^ 2 * eye (α + 2 * ν) ρ τ))

section numbers
variable (α0 : 0 < α) (ν0 : 0 < ν) (ρ0 : 0 < ρ) (τ : ℝ)
include α0 ν0 ρ0

theorem tilt_under : conj (eye (α + 2 * ν) ρ τ) - ‖eye α ρ τ‖ ^ 2 * eye (α + 2 * ν) ρ τ ≠ 0 := fun h => by
  have b0 := eye_pos (A := α + 2 * ν) (by positivity) ρ0 τ
  have a1 := eye_small (ρ := ρ) α0 τ
  have e := congrArg norm (sub_eq_zero.mp h)
  rw [Complex.norm_conj, norm_mul, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at e
  nlinarith [norm_nonneg (eye α ρ τ), pow_lt_one₀ (norm_nonneg (eye α ρ τ)) a1 two_ne_zero]

/-- **The determinant is one.** -/
theorem level_tilt : level α ν ρ τ ^ 2 - ‖tilt α ν ρ τ‖ ^ 2 = 1 := by
  have b0 : 0 < α + 2 * ν := by positivity
  have hα := eye_size α0 ρ0 τ
  have hβ := eye_size b0 ρ0 τ
  obtain ⟨x, y⟩ := eye_parts (ρ := ρ) b0 τ
  have s0 := eye_pos α0 ρ0 τ
  have s1 := eye_small (ρ := ρ) α0 τ
  have t0 := eye_pos b0 ρ0 τ
  have t1 := eye_small (ρ := ρ) b0 τ
  have f := force_sq α0 ν0
  have ne := tilt_under α0 ν0 ρ0 τ
  have q : ‖tilt α ν ρ τ‖ ^ 2 = 4 * force α ν ^ 2 * ‖eye α ρ τ‖ ^ 2 * ‖eye (α + 2 * ν) ρ τ‖ ^ 2 / (ρ ^ 2 * (((eye (α + 2 * ν) ρ τ).re * (1 - ‖eye α ρ τ‖ ^ 2)) ^ 2 + ((eye (α + 2 * ν) ρ τ).im * (1 + ‖eye α ρ τ‖ ^ 2)) ^ 2)) := by
    have e : ‖conj (eye (α + 2 * ν) ρ τ) - ‖eye α ρ τ‖ ^ 2 * eye (α + 2 * ν) ρ τ‖ ^ 2 = ((eye (α + 2 * ν) ρ τ).re * (1 - ‖eye α ρ τ‖ ^ 2)) ^ 2 + ((eye (α + 2 * ν) ρ τ).im * (1 + ‖eye α ρ τ‖ ^ 2)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.ofReal_pow]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [tilt, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real, div_pow, mul_pow ‖ρ‖, e]
    simp only [Complex.norm_ofNat, mul_one, mul_pow, Real.norm_eq_abs, sq_abs]
    norm_num
  rw [q, f, level]
  set u := eye (α + 2 * ν) ρ τ
  set s := ‖eye α ρ τ‖
  set t := ‖u‖
  have p1 : 0 < 1 - s ^ 2 := by nlinarith
  have p2 : 0 < 1 - t ^ 2 := by nlinarith
  have ex : u.re = -2 * τ * t ^ 2 / (ρ * (1 + t ^ 2)) := by rw [eq_div_iff (by positivity)]; linarith
  have ey : u.im = -2 * (α + 2 * ν) * t ^ 2 / (ρ * (1 - t ^ 2)) := by rw [eq_div_iff (by positivity)]; linarith
  have K : (u.re * (1 - s ^ 2)) ^ 2 + (u.im * (1 + s ^ 2)) ^ 2 = t ^ 2 * (1 + s ^ 2) ^ 2 - 16 * s ^ 2 * t ^ 4 * τ ^ 2 / (ρ ^ 2 * (1 + t ^ 2) ^ 2) := by
    rw [ex, ey]
    have : ((-2 * (α + 2 * ν) * t ^ 2 / (ρ * (1 - t ^ 2)) * (1 + s ^ 2)) ^ 2) = 4 * (α + 2 * ν) ^ 2 * t ^ 4 * (1 + s ^ 2) ^ 2 / (ρ ^ 2 * (1 - t ^ 2) ^ 2) := by field_simp; ring
    rw [this, hβ]
    field_simp
    ring
  have K0 : 0 < t ^ 2 * (1 + s ^ 2) ^ 2 - 16 * s ^ 2 * t ^ 4 * τ ^ 2 / (ρ ^ 2 * (1 + t ^ 2) ^ 2) := by
    rw [← K]
    have : u.im ≠ 0 := by rw [ey]; exact div_ne_zero (by simp; exact ⟨by positivity, by positivity⟩) (by positivity)
    positivity
  rw [K, hβ, hα]
  have K1 : ρ ^ 2 * (1 + t ^ 2) ^ 2 * (1 + s ^ 2) ^ 2 - 16 * s ^ 2 * t ^ 2 * τ ^ 2 ≠ 0 := by
    intro h
    refine K0.ne' ?_
    field_simp
    linear_combination t ^ 2 * h
  have p1' := p1.ne'
  have p2' := p2.ne'
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ρ ^ 2 * (1 + t ^ 2) ^ 2 * (1 + s ^ 2) ^ 2 - 16 * s ^ 2 * t ^ 2 * τ ^ 2 := ⟨_, rfl⟩
  have e : t ^ 2 * (1 + s ^ 2) ^ 2 - 16 * s ^ 2 * t ^ 4 * τ ^ 2 / (ρ ^ 2 * (1 + t ^ 2) ^ 2) = t ^ 2 * κ / (ρ ^ 2 * (1 + t ^ 2) ^ 2) := by
    rw [hκ]
    field_simp
  rw [← hκ] at K1
  rw [e]
  field_simp
  rw [hκ]
  ring
end numbers

/-! ### The two factors -/

/-- One over the square root of `1 - u z`. -/
noncomputable def half (u z : ℂ) : ℂ := Complex.exp (-(Complex.log (1 - u * z) / 2))

/-- The derivative of the logarithm. -/
theorem log_derives {w : ℂ} (h : w ∈ Complex.slitPlane) : HasDerivAt Complex.log w⁻¹ w := by
  have n : w ≠ 0 := Complex.slitPlane_ne_zero h
  have := HasDerivAt.of_local_left_inverse (continuousAt_clog h) (Complex.hasDerivAt_exp (Complex.log w)) (Complex.exp_ne_zero _) (by
    filter_upwards [isOpen_ne.mem_nhds n] with y hy using Complex.exp_log hy)
  rwa [Complex.exp_log n] at this

section half
variable {u z : ℂ}

theorem half_re (hu : ‖u‖ < 1) (hz : ‖z‖ ≤ 1) : 0 < (1 - u * z).re := by
  have : ‖u * z‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg u, norm_nonneg z]
  rw [Complex.sub_re, Complex.one_re]
  linarith [Complex.re_le_norm (u * z)]

theorem half_sq (hu : ‖u‖ < 1) (hz : ‖z‖ ≤ 1) : half u z ^ 2 * (1 - u * z) = 1 := by
  have n : 1 - u * z ≠ 0 := fun h => by have := half_re hu hz; rw [h, Complex.zero_re] at this; exact lt_irrefl _ this
  rw [half, ← Complex.exp_nat_mul]
  nth_rw 2 [← Complex.exp_log n]
  rw [← Complex.exp_add]
  push_cast
  rw [show 2 * -(Complex.log (1 - u * z) / 2) + Complex.log (1 - u * z) = 0 by ring, Complex.exp_zero]

theorem half_norm (hu : ‖u‖ < 1) (hz : ‖z‖ ≤ 1) : ‖half u z‖ ^ 2 * ‖1 - u * z‖ = 1 := by
  rw [← norm_pow, ← norm_mul, half_sq hu hz, norm_one]

theorem half_zero (u : ℂ) : half u 0 = 1 := by simp [half]

theorem half_good (hu : ‖u‖ < 1) : Good (half u) := by
  refine DifferentiableOn.diffContOnCl fun z hz => ?_
  rw [closure_ball _ one_ne_zero] at hz
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  have d : DifferentiableAt ℂ (fun z => 1 - u * z) z := (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
  have e : HasDerivAt (fun z => Complex.log (1 - u * z)) _ z := HasDerivAt.comp (h₂ := Complex.log) z (log_derives (Or.inl (half_re hu hz'))) d.hasDerivAt
  exact ((e.differentiableAt.div_const 2).neg.cexp).differentiableWithinAt
end half

/-- The four square roots together. -/
noncomputable def fourth (a b z : ℂ) : ℂ := half a z * half (conj a) z * (half b z * half (conj b) z)

theorem fourth_sq {a b z : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hz : ‖z‖ ≤ 1) : fourth a b z ^ 2 * ((1 - a * z) * (1 - conj a * z) * ((1 - b * z) * (1 - conj b * z))) = 1 := by
  have h1 := half_sq ha hz
  have h2 := half_sq (u := conj a) (by rwa [RCLike.norm_conj]) hz
  have h3 := half_sq hb hz
  have h4 := half_sq (u := conj b) (by rwa [RCLike.norm_conj]) hz
  calc _ = half a z ^ 2 * (1 - a * z) * (half (conj a) z ^ 2 * (1 - conj a * z)) * (half b z ^ 2 * (1 - b * z) * (half (conj b) z ^ 2 * (1 - conj b * z))) := by rw [fourth]; ring
    _ = 1 := by rw [h1, h2, h3, h4]; norm_num

theorem fourth_norm {a b z : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hz : ‖z‖ ≤ 1) : ‖fourth a b z‖ ^ 2 * (‖1 - a * z‖ * ‖1 - conj a * z‖ * (‖1 - b * z‖ * ‖1 - conj b * z‖)) = 1 := by
  rw [← norm_pow, ← norm_mul, ← norm_mul, ← norm_mul, ← norm_mul, fourth_sq ha hb hz, norm_one]

/-- **The metric at an event in the circular directions.** -/
noncomputable def place (α ν ρ τ : ℝ) : Matrix Bool Bool ℂ := fun x y => match x, y with
  | false, false => level α ν ρ τ
  | false, true => tilt α ν ρ τ
  | true, false => conj (tilt α ν ρ τ)
  | true, true => level α ν ρ τ

/-- The ratio of the sizes of the two points. -/
noncomputable def ratio (α ν ρ τ : ℝ) : ℝ := ‖eye α ρ τ‖ / ‖eye (α + 2 * ν) ρ τ‖

/-- The analytic factor. -/
noncomputable def lead (α ν ρ τ : ℝ) (z : ℂ) : Matrix Bool Bool ℂ := fun x y =>
  let b := eye (α + 2 * ν) ρ τ
  let k : ℂ := ratio α ν ρ τ
  let c : ℂ := level α ν ρ τ
  let η := tilt α ν ρ τ
  fourth (eye α ρ τ) b z * match x, y with
  | false, false => (1 - k * c * conj b * z) * (1 - b * z)
  | false, true => k * η * b * z * (1 - conj b * z)
  | true, false => k * conj η * conj b * z * (1 - b * z)
  | true, true => (1 - k * c * b * z) * (1 - conj b * z)

/-- Its inverse. -/
noncomputable def lag (α ν ρ τ : ℝ) (z : ℂ) : Matrix Bool Bool ℂ := fun x y =>
  let b := eye (α + 2 * ν) ρ τ
  let k : ℂ := ratio α ν ρ τ
  let c : ℂ := level α ν ρ τ
  let η := tilt α ν ρ τ
  fourth (eye α ρ τ) b z * match x, y with
  | false, false => (1 - conj b * z) * (1 - k * c * b * z)
  | false, true => -((1 - conj b * z) * (k * η * b * z))
  | true, false => -((1 - b * z) * (k * conj η * conj b * z))
  | true, true => (1 - b * z) * (1 - k * c * conj b * z)

/-- The metric on the axis in the circular directions. -/
noncomputable def mold (α ν w : ℝ) : Matrix Bool Bool ℂ := fun x y => (match x, y with
  | false, false => (α + 2 * ν) ^ 2 + w ^ 2
  | false, true => force α ν * (α + 2 * ν - w * Complex.I)
  | true, false => force α ν * (α + 2 * ν + w * Complex.I)
  | true, true => (α + 2 * ν) ^ 2 + w ^ 2) / ((far α w * far (α + 2 * ν) w : ℝ) : ℂ)

theorem mold_shape (α ν w : ℝ) (a b : Bool) : (back * mold α ν w * forth) a b = shape α ν a b w := by
  rw [turned_entries]
  have := Complex.I_sq
  cases a <;> cases b <;> simp only [mold, shape] <;> push_cast
  · ring
  · linear_combination -(w * force α ν / (far α w * far (α + 2 * ν) w) : ℂ) * this
  · linear_combination -(w * force α ν / (far α w * far (α + 2 * ν) w) : ℂ) * this
  · ring

/-- The identities behind the splitting. -/
theorem core {b b' c η η' k z z' m : ℂ} (zz : z * z' = 1) (one : c ^ 2 - η * η' = 1) (h : c * (1 + k ^ 2 * (b * b')) = k * (1 + b * b')) (hη : η - k ^ 2 * b ^ 2 * η = m) :
    (1 - k * c * b * z') * c * (1 - k * c * b' * z) + (1 - k * c * b * z') * η * (k * η' * b' * z) + k * η * b * z' * η' * (1 - k * c * b' * z) + k * η * b * z' * c * (k * η' * b' * z) = k * (1 - b' * z) * (1 - b * z')
    ∧ (1 - k * c * b * z') * c * (k * η * b * z) + (1 - k * c * b * z') * η * (1 - k * c * b * z) + k * η * b * z' * η' * (k * η * b * z) + k * η * b * z' * c * (1 - k * c * b * z) = m := by
  constructor
  · linear_combination (k ^ 2 * c * b * b' * (c ^ 2 - η * η') - k * b * b') * zz + h + (k ^ 2 * b * b' * c - k * (b * z' + b' * z)) * one
  · linear_combination (-(k ^ 2 * b ^ 2 * η) * (c ^ 2 - η * η')) * zz + hη - k ^ 2 * b ^ 2 * η * one

section cut
variable (α0 : 0 < α) (ν0 : 0 < ν) (ρ0 : 0 < ρ) (τ : ℝ)
include α0 ν0 ρ0

/-- The relations between the numbers. -/
theorem numbers : let b := eye (α + 2 * ν) ρ τ; let k : ℂ := ratio α ν ρ τ; let c : ℂ := level α ν ρ τ; let η := tilt α ν ρ τ
    c ^ 2 - η * conj η = 1 ∧ c * (1 + k ^ 2 * (b * conj b)) = k * (1 + b * conj b) ∧ η - k ^ 2 * b ^ 2 * η = 2 * Complex.I * force α ν * b * k / ρ ∧ conj η - k ^ 2 * conj b ^ 2 * conj η = -(2 * Complex.I * force α ν * conj b * k / ρ) ∧ k * c * (b + conj b) = eye α ρ τ + conj (eye α ρ τ) ∧ k ^ 2 * (b * conj b) = eye α ρ τ * conj (eye α ρ τ) := by
  intro b k c η
  have b0 : 0 < α + 2 * ν := by positivity
  have s0 := eye_pos α0 ρ0 τ
  have t0 := eye_pos b0 ρ0 τ
  have hb : b * conj b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have ha : eye α ρ τ * conj (eye α ρ τ) = ((‖eye α ρ τ‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hη : η * conj η = ((‖η‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have t0' : ‖b‖ ≠ 0 := t0.ne'
  have kd : k = ((‖eye α ρ τ‖ / ‖b‖ : ℝ) : ℂ) := rfl
  have cd : c = (((1 + ‖b‖ ^ 2) * ‖eye α ρ τ‖ / (‖b‖ * (1 + ‖eye α ρ τ‖ ^ 2)) : ℝ) : ℂ) := rfl
  have ρ0' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ρ0.ne'
  have hk : k ^ 2 * (b * conj b) = eye α ρ τ * conj (eye α ρ τ) := by
    rw [hb, ha, kd]
    norm_cast
    rw [div_pow, div_mul_cancel₀]
    exact pow_ne_zero 2 t0'
  have under := tilt_under α0 ν0 ρ0 τ
  have first : η - k ^ 2 * b ^ 2 * η = 2 * Complex.I * force α ν * b * k / ρ := by
    have bn : conj b ≠ 0 := (map_ne_zero _).mpr (eye_ne b0 ρ0 τ)
    have e : η * (ρ * (conj b - ‖eye α ρ τ‖ ^ 2 * b)) = 2 * Complex.I * force α ν * ‖eye α ρ τ‖ * ‖b‖ := div_mul_cancel₀ _ (mul_ne_zero ρ0' under)
    have r : (‖eye α ρ τ‖ : ℂ) * ‖b‖ = k * (b * conj b) := by
      rw [hb, kd]
      norm_cast
      field_simp
    have sq : (‖eye α ρ τ‖ : ℂ) ^ 2 = k ^ 2 * (b * conj b) := by rw [hk, ha]; push_cast; rfl
    rw [eq_div_iff ρ0']
    refine mul_right_cancel₀ bn ?_
    rw [sq] at e
    linear_combination e + 2 * Complex.I * force α ν * r
  refine ⟨?_, ?_, first, ?_, ?_, hk⟩
  · rw [hη]
    show ((level α ν ρ τ : ℝ) : ℂ) ^ 2 - ((‖tilt α ν ρ τ‖ ^ 2 : ℝ) : ℂ) = 1
    exact_mod_cast level_tilt α0 ν0 ρ0 τ
  · rw [hk, ha, hb, kd, cd]
    norm_cast
    have : 1 + ‖eye α ρ τ‖ ^ 2 ≠ 0 := by positivity
    field_simp
  · have := congrArg conj first
    simp only [map_sub, map_mul, map_pow, map_div₀, Complex.conj_ofReal, Complex.conj_I, k] at this
    rw [show conj (2 : ℂ) = 2 from map_ofNat _ 2] at this
    rw [this]
    ring
  · obtain ⟨x, _⟩ := eye_parts (ρ := ρ) α0 τ
    obtain ⟨y, _⟩ := eye_parts (ρ := ρ) b0 τ
    rw [Complex.add_conj, Complex.add_conj, kd, cd]
    norm_cast
    have s0' : ‖eye α ρ τ‖ ≠ 0 := s0.ne'
    have ex : (eye α ρ τ).re = -2 * τ * ‖eye α ρ τ‖ ^ 2 / (ρ * (1 + ‖eye α ρ τ‖ ^ 2)) := by rw [eq_div_iff (by positivity)]; linarith
    have ey : b.re = -2 * τ * ‖b‖ ^ 2 / (ρ * (1 + ‖b‖ ^ 2)) := by rw [eq_div_iff (by positivity)]; linarith
    rw [ex, ey]
    have : 1 + ‖eye α ρ τ‖ ^ 2 ≠ 0 := by positivity
    have : 1 + ‖b‖ ^ 2 ≠ 0 := by positivity
    field_simp

omit α0 ν0 ρ0 in
/-- On the circle around the event the complex time is a product. -/
theorem eye_circle {A : ℝ} (A0 : 0 < A) (ρ τ θ : ℝ) : 2 * eye A ρ τ * (A + (τ + ρ * Real.cos θ : ℝ) * Complex.I) = -(Complex.I * ρ) * ((1 - eye A ρ τ * rim θ) * (1 - eye A ρ τ * conj (rim θ))) := by
  have h := eye_square (ρ := ρ) A0 τ
  have z1 := rim_conj θ
  have z2 := rim_cos θ
  have i := Complex.I_sq
  push_cast at z2 ⊢
  linear_combination Complex.I * h - Complex.I * ρ * eye A ρ τ * z2 + Complex.I * ρ * eye A ρ τ ^ 2 * z1 + 2 * eye A ρ τ * (A + τ * Complex.I) * i

omit α0 ν0 in
theorem eye_far {A : ℝ} (A0 : 0 < A) (θ : ℝ) : 2 * ‖eye A ρ τ‖ * far A (τ + ρ * Real.cos θ) = ρ * (‖1 - eye A ρ τ * rim θ‖ * ‖1 - conj (eye A ρ τ) * rim θ‖) := by
  have e := congrArg norm (eye_circle A0 ρ τ θ)
  have c : ‖1 - eye A ρ τ * conj (rim θ)‖ = ‖1 - conj (eye A ρ τ) * rim θ‖ := by
    rw [← Complex.norm_conj, map_sub, map_mul, Complex.conj_conj, map_one]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg ρ0.le, c, add_comm (A : ℂ), far_norm] at e
  simpa using e

/-- The size of the common factor. -/
theorem fourth_far (θ : ℝ) : ‖fourth (eye α ρ τ) (eye (α + 2 * ν) ρ τ) (rim θ)‖ ^ 2 * (4 * ‖eye α ρ τ‖ * ‖eye (α + 2 * ν) ρ τ‖) * (far α (τ + ρ * Real.cos θ) * far (α + 2 * ν) (τ + ρ * Real.cos θ)) = ρ ^ 2 := by
  have b0 : 0 < α + 2 * ν := by positivity
  have hz : ‖rim θ‖ ≤ 1 := by simpa using rim_mem θ
  have n := fourth_norm (eye_small (ρ := ρ) α0 τ) (eye_small (ρ := ρ) b0 τ) hz
  have e1 := eye_far ρ0 τ α0 θ
  have e2 := eye_far ρ0 τ b0 θ
  calc _ = ‖fourth (eye α ρ τ) (eye (α + 2 * ν) ρ τ) (rim θ)‖ ^ 2 * ((2 * ‖eye α ρ τ‖ * far α (τ + ρ * Real.cos θ)) * (2 * ‖eye (α + 2 * ν) ρ τ‖ * far (α + 2 * ν) (τ + ρ * Real.cos θ))) := by ring
    _ = ρ ^ 2 * (‖fourth (eye α ρ τ) (eye (α + 2 * ν) ρ τ) (rim θ)‖ ^ 2 * (‖1 - eye α ρ τ * rim θ‖ * ‖1 - conj (eye α ρ τ) * rim θ‖ * (‖1 - eye (α + 2 * ν) ρ τ * rim θ‖ * ‖1 - conj (eye (α + 2 * ν) ρ τ) * rim θ‖))) := by rw [e1, e2]; ring
    _ = _ := by rw [n, mul_one]

omit α0 ν0 ρ0 in
/-- The common factor against the entries. -/
theorem last {S s t D r k b b' z z' B B' f : ℂ} (hS : S * (4 * s * t) * D = r ^ 2) (hk : k * (b * b') = s * t) (s0 : s ≠ 0) (t0 : t ≠ 0) (r0 : r ≠ 0) (D0 : D ≠ 0) (hB : 2 * b * B = -(Complex.I * r) * ((1 - b * z) * (1 - b * z'))) (hB' : 2 * b' * B' = Complex.I * r * ((1 - b' * z') * (1 - b' * z))) :
    S * ((1 - b * z) * (1 - b * z')) * (k * ((1 - b' * z') * (1 - b' * z))) = B * B' / D ∧ S * ((1 - b' * z') * (1 - b' * z)) * (2 * Complex.I * f * b * k / r) = f * B' / D ∧ S * ((1 - b * z) * (1 - b * z')) * (-(2 * Complex.I * f * b' * k / r)) = f * B / D := by
  have i := Complex.I_sq
  have I0 := Complex.I_ne_zero
  have e : (1 - b * z) * (1 - b * z') = 2 * Complex.I * b * B / r := by
    rw [eq_div_iff r0]
    linear_combination -Complex.I * hB + (1 - b * z) * (1 - b * z') * r * i
  have e' : (1 - b' * z') * (1 - b' * z) = -(2 * Complex.I * b' * B' / r) := by
    rw [← neg_div, eq_div_iff r0]
    linear_combination Complex.I * hB' + (1 - b' * z') * (1 - b' * z) * r * i
  have eS : S = r ^ 2 / (4 * s * t * D) := by rw [eq_div_iff (by simp [s0, t0, D0])]; linear_combination hS
  have ek : k * b * b' = s * t := by linear_combination hk
  rw [e, e', eS]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination -4 * B * B' * k * b * b' * i + 4 * B * B' * ek
  · field_simp
    linear_combination -4 * B' * f * k * b * b' * i + 4 * B' * f * ek
  · field_simp
    linear_combination -4 * B * f * k * b * b' * i + 4 * B * f * ek

/-- **The metric on the circle around an event splits.** -/
theorem whirl_cut : Cut (fun θ => mold α ν (τ + ρ * Real.cos θ)) (place α ν ρ τ) (lead α ν ρ τ) (lag α ν ρ τ) := by
  have b0 : 0 < α + 2 * ν := by positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := numbers α0 ν0 ρ0 τ
  have ha := eye_small (ρ := ρ) α0 τ
  have hb := eye_small (ρ := ρ) b0 τ
  have fg : Good (fourth (eye α ρ τ) (eye (α + 2 * ν) ρ τ)) :=
    ((half_good ha).mul (half_good (by rwa [RCLike.norm_conj]))).mul ((half_good hb).mul (half_good (by rwa [RCLike.norm_conj])))
  have zg : Good fun z => z := differentiable_id.diffContOnCl
  have lin : ∀ e : ℂ, Good fun z => 1 - e * z := fun e => (differentiable_const _ |>.sub ((differentiable_const _).mul differentiable_id)).diffContOnCl
  have f0 : fourth (eye α ρ τ) (eye (α + 2 * ν) ρ τ) 0 = 1 := by simp [fourth, half_zero]
  refine ⟨fun θ => ?_, fun x y => ?_, fun x y => ?_, ?_, ?_, fun θ => ?_⟩
  · have hk : (ratio α ν ρ τ : ℂ) * (eye (α + 2 * ν) ρ τ * conj (eye (α + 2 * ν) ρ τ)) = ‖eye α ρ τ‖ * ‖eye (α + 2 * ν) ρ τ‖ := by
      have := (eye_pos b0 ρ0 τ).ne'
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ratio]
      norm_cast
      field_simp
    have hS : conj (fourth (eye α ρ τ) (eye (α + 2 * ν) ρ τ) (rim θ)) * fourth (eye α ρ τ) (eye (α + 2 * ν) ρ τ) (rim θ) * (4 * ‖eye α ρ τ‖ * ‖eye (α + 2 * ν) ρ τ‖) * ((far α (τ + ρ * Real.cos θ) * far (α + 2 * ν) (τ + ρ * Real.cos θ) : ℝ) : ℂ) = (ρ : ℂ) ^ 2 := by
      rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact_mod_cast fourth_far α0 ν0 ρ0 τ θ
    have hB := eye_circle b0 ρ τ θ
    have hB' := congrArg conj hB
    have D0 : ((far α (τ + ρ * Real.cos θ) * far (α + 2 * ν) (τ + ρ * Real.cos θ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos (far_pos α0 _) (far_pos b0 _)).ne'
    have zz := rim_conj θ
    simp only [map_mul, map_add, map_sub, map_neg, map_one, Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj, show conj (2 : ℂ) = 2 from map_ofNat _ 2] at hB'
    obtain ⟨l1, l2, l3⟩ := last (f := force α ν) hS hk (Complex.ofReal_ne_zero.mpr (eye_pos α0 ρ0 τ).ne') (Complex.ofReal_ne_zero.mpr (eye_pos b0 ρ0 τ).ne') (Complex.ofReal_ne_zero.mpr ρ0.ne') D0 hB (B' := ((α + 2 * ν : ℝ) : ℂ) - ((τ + ρ * Real.cos θ : ℝ) : ℂ) * Complex.I) (by linear_combination hB')
    obtain ⟨c1, c2⟩ := core zz h1 h2 h3
    obtain ⟨c3, c4⟩ := core (c := (level α ν ρ τ : ℂ)) (k := (ratio α ν ρ τ : ℂ)) (b := conj (eye (α + 2 * ν) ρ τ)) (b' := eye (α + 2 * ν) ρ τ) (η := conj (tilt α ν ρ τ)) (η' := tilt α ν ρ τ) zz (by linear_combination h1) (by linear_combination h2) h4
    have i := Complex.I_sq
    set w := τ + ρ * Real.cos θ
    set D : ℂ := ((far α w * far (α + 2 * ν) w : ℝ) : ℂ)
    have eβ : ((α + 2 * ν : ℝ) : ℂ) = α + 2 * ν := by push_cast; ring
    ext x y
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool]
    cases x <;> cases y <;> simp only [mold, place, lead, RCLike.star_def, map_mul, map_sub, map_one, Complex.conj_ofReal, Complex.conj_conj, show ((far α w * far (α + 2 * ν) w : ℝ) : ℂ) = D from rfl]
    · trans ((α + 2 * ν : ℝ) + w * Complex.I) * ((α + 2 * ν : ℝ) - w * Complex.I) / D
      · rw [eβ]; linear_combination ((w : ℂ) ^ 2 / D) * i
      · rw [← l1]; linear_combination -(conj (fourth (eye α ρ τ) (eye (α + 2 * ν) ρ τ) (rim θ)) * fourth (eye α ρ τ) (eye (α + 2 * ν) ρ τ) (rim θ)) * ((1 - conj (eye (α + 2 * ν) ρ τ) * conj (rim θ)) * (1 - eye (α + 2 * ν) ρ τ * rim θ)) * c1
    · trans force α ν * ((α + 2 * ν : ℝ) - w * Complex.I) / D
      · rw [eβ]
      · rw [← l2]; linear_combination -(conj (fourth (eye α ρ τ) (eye (α + 2 * ν) ρ τ) (rim θ)) * fourth (eye α ρ τ) (eye (α + 2 * ν) ρ τ) (rim θ)) * ((1 - conj (eye (α + 2 * ν) ρ τ) * conj (rim θ)) * (1 - conj (eye (α + 2 * ν) ρ τ) * rim θ)) * c2
    · trans force α ν * ((α + 2 * ν : ℝ) + w * Complex.I) / D
      · rw [eβ]
      · rw [← l3]; linear_combination -(conj (fourth (eye α ρ τ) (eye (α + 2 * ν) ρ τ) (rim θ)) * fourth (eye α ρ τ) (eye (α + 2 * ν) ρ τ) (rim θ)) * ((1 - eye (α + 2 * ν) ρ τ * conj (rim θ)) * (1 - eye (α + 2 * ν) ρ τ * rim θ)) * c4
    · trans ((α + 2 * ν : ℝ) + w * Complex.I) * ((α + 2 * ν : ℝ) - w * Complex.I) / D
      · rw [eβ]; linear_combination ((w : ℂ) ^ 2 / D) * i
      · rw [← l1]; linear_combination -(conj (fourth (eye α ρ τ) (eye (α + 2 * ν) ρ τ) (rim θ)) * fourth (eye α ρ τ) (eye (α + 2 * ν) ρ τ) (rim θ)) * ((1 - eye (α + 2 * ν) ρ τ * conj (rim θ)) * (1 - conj (eye (α + 2 * ν) ρ τ) * rim θ)) * c3
  · cases x <;> cases y <;> simp only [lead]
    · exact fg.mul ((lin _).mul (lin _))
    · exact fg.mul (((Good.const _).mul zg).mul (lin _))
    · exact fg.mul (((Good.const _).mul zg).mul (lin _))
    · exact fg.mul ((lin _).mul (lin _))
  · cases x <;> cases y <;> simp only [lag]
    · exact fg.mul ((lin _).mul (lin _))
    · exact fg.mul (DiffContOnCl.neg ((lin _).mul ((Good.const _).mul zg)))
    · exact fg.mul (DiffContOnCl.neg ((lin _).mul ((Good.const _).mul zg)))
    · exact fg.mul ((lin _).mul (lin _))
  · ext x y
    cases x <;> cases y <;> simp [lead, f0]
  · ext x y
    cases x <;> cases y <;> simp [lag, f0]
  · have hz : ‖rim θ‖ ≤ 1 := by simpa using rim_mem θ
    have sq := fourth_sq ha hb hz
    ext x y
    set z := rim θ
    set a := eye α ρ τ
    set b := eye (α + 2 * ν) ρ τ
    set c : ℂ := (level α ν ρ τ : ℂ)
    set k : ℂ := (ratio α ν ρ τ : ℂ)
    set η := tilt α ν ρ τ
    have two : (1 - a * z) * (1 - conj a * z) = 1 - k * c * (b + conj b) * z + k ^ 2 * (b * conj b) * z ^ 2 := by rw [h5, h6]; ring
    have sq' : fourth a b z ^ 2 * ((1 - k * c * (b + conj b) * z + k ^ 2 * (b * conj b) * z ^ 2) * ((1 - b * z) * (1 - conj b * z))) = 1 := by rw [← two]; exact sq
    cases x <;> cases y <;> simp only [Matrix.mul_apply, Fintype.sum_bool, lead, lag, Matrix.one_apply, if_true, Bool.false_eq_true, Bool.true_eq_false, if_false]
    · linear_combination sq' + fourth a b z ^ 2 * (1 - b * z) * (1 - conj b * z) * k ^ 2 * b * conj b * z ^ 2 * h1
    · ring
    · ring
    · linear_combination sq' + fourth a b z ^ 2 * (1 - b * z) * (1 - conj b * z) * k ^ 2 * b * conj b * z ^ 2 * h1
end cut

/-- **The metric at an event.** -/
noncomputable def event (α ν : ℝ) (a b : Bool) (ρ τ : ℝ) : ℝ := match a, b with
  | false, false => level α ν ρ τ + (tilt α ν ρ τ).re
  | false, true => -(tilt α ν ρ τ).im
  | true, false => -(tilt α ν ρ τ).im
  | true, true => level α ν ρ τ - (tilt α ν ρ τ).re

theorem event_place (α ν ρ τ : ℝ) (a b : Bool) : (back * place α ν ρ τ * forth) a b = event α ν a b ρ τ := by
  rw [turned_entries]
  have x := Complex.re_add_im (tilt α ν ρ τ)
  have y : conj (tilt α ν ρ τ) = (tilt α ν ρ τ).re - (tilt α ν ρ τ).im * Complex.I := Complex.ext (by simp) (by simp)
  have i := Complex.I_sq
  cases a <;> cases b <;> simp only [place, event, y] <;> push_cast
  · linear_combination -(1 / 2 : ℂ) * x
  · linear_combination -(Complex.I / 2) * x + ((tilt α ν ρ τ).im : ℂ) * i
  · linear_combination -(Complex.I / 2) * x + ((tilt α ν ρ τ).im : ℂ) * i
  · linear_combination (1 / 2 : ℂ) * x

section least
variable (α0 : 0 < α) (ν0 : 0 < ν) (ρ0 : 0 < ρ) (τ : ℝ)
include α0 ν0 ρ0

/-- The determinant is one. -/
theorem event_det : event α ν false false ρ τ * event α ν true true ρ τ - event α ν false true ρ τ * event α ν true false ρ τ = 1 := by
  have h := level_tilt α0 ν0 ρ0 τ
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  simp only [event]
  linarith

theorem level_pos : 0 < level α ν ρ τ := by
  have := eye_pos α0 ρ0 τ
  have := eye_pos (A := α + 2 * ν) (by positivity) ρ0 τ
  rw [level]
  positivity

/-- All lengths are positive. -/
theorem event_pos : 0 < event α ν false false ρ τ ∧ 0 < event α ν true true ρ τ := by
  have h := level_tilt α0 ν0 ρ0 τ
  have c := level_pos α0 ν0 ρ0 τ
  have r := Complex.abs_re_le_norm (tilt α ν ρ τ)
  have : ‖tilt α ν ρ τ‖ < level α ν ρ τ := by nlinarith [norm_nonneg (tilt α ν ρ τ)]
  have := abs_le.mp r
  constructor <;> simp only [event] <;> linarith

/-- The metric on the circle around the event splits, in the old directions. -/
theorem event_split : Split (fun θ a b => (shape α ν a b (τ + ρ * Real.cos θ) : ℂ)) (fun a b => (event α ν a b ρ τ : ℂ)) (fun z a b => (back * lead α ν ρ τ z * forth) a b) fun z a b => (back * lag α ν ρ τ z * forth) a b := by
  have h := ((whirl_cut α0 ν0 ρ0 τ).turn back_forth forth_back two_ne_zero back_star).split
  simp only [mold_shape, event_place] at h
  exact h

/-- The square of the length of a vector at the event. -/
noncomputable def long (α ν ρ τ : ℝ) (v : Bool → ℂ) : ℝ := event α ν false false ρ τ * ‖v false‖ ^ 2 + 2 * event α ν false true ρ τ * (conj (v false) * v true).re + event α ν true true ρ τ * ‖v true‖ ^ 2

omit α0 ν0 ρ0 in
theorem long_form (ρ τ : ℝ) (v : Bool → ℂ) : form (fun a b => (event α ν a b ρ τ : ℂ)) v = (long α ν ρ τ v : ℂ) := by
  have e : conj (v true) * v false = conj (conj (v false) * v true) := by rw [map_mul, Complex.conj_conj, mul_comm]
  have s : event α ν true false ρ τ = event α ν false true ρ τ := rfl
  have t := Complex.add_conj (conj (v false) * v true)
  have n : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have n1 := n (v false)
  have n2 := n (v true)
  simp only [form, Fintype.sum_bool, long, s]
  push_cast at n1 n2 t ⊢
  linear_combination (event α ν false false ρ τ : ℂ) * n1 + (event α ν true true ρ τ : ℂ) * n2 + (event α ν false true ρ τ : ℂ) * t + (event α ν false true ρ τ : ℂ) * e

theorem long_nonneg (v : Bool → ℂ) : 0 ≤ long α ν ρ τ v := by
  obtain ⟨p, q⟩ := event_pos α0 ν0 ρ0 τ
  have d := event_det α0 ν0 ρ0 τ
  rw [show event α ν true false ρ τ = event α ν false true ρ τ from rfl] at d
  have k := (abs_le.mp ((Complex.abs_re_le_norm (conj (v false) * v true)).trans (by rw [norm_mul, RCLike.norm_conj]))).1
  have k' := (abs_le.mp ((Complex.abs_re_le_norm (conj (v false) * v true)).trans (by rw [norm_mul, RCLike.norm_conj]))).2
  rw [long]
  set x := ‖v false‖
  set y := ‖v true‖
  set m := event α ν false true ρ τ
  set E := event α ν false false ρ τ
  set G := event α ν true true ρ τ
  have x0 : 0 ≤ x := norm_nonneg _
  have y0 : 0 ≤ y := norm_nonneg _
  have low : -(|m| * (x * y)) ≤ m * (conj (v false) * v true).re := by
    have := abs_le.mp ((abs_mul m (conj (v false) * v true).re).le.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨k, k'⟩) (abs_nonneg m)))
    exact this.1
  have m2 : |m| ^ 2 ≤ E * G := by rw [sq_abs]; nlinarith
  have : 0 ≤ E * (E * x ^ 2 - 2 * (|m| * (x * y)) + G * y ^ 2) := by
    have : E * (E * x ^ 2 - 2 * (|m| * (x * y)) + G * y ^ 2) = (E * x - |m| * y) ^ 2 + (E * G - |m| ^ 2) * y ^ 2 := by ring
    rw [this]
    have := mul_nonneg (sub_nonneg.mpr m2) (sq_nonneg y)
    positivity
  have := nonneg_of_mul_nonneg_right this p
  linarith

/-- **The metric at the event is the least value.** Among all trials with the vector `v` in the middle, the average length over the circle around the event has a least value. It is the length of `v` in the metric `event`. -/
theorem event_least (v : Bool → ℂ) : IsLeast {s : ℝ | ∃ p, Trial p v ∧ s = (average (fun a b t => (shape α ν a b t : ℂ)) p ρ τ).re} (long α ν ρ τ v) := by
  have := least (event_split α0 ν0 ρ0 τ) (fun u => by rw [long_form, Complex.ofReal_re]; exact long_nonneg α0 ν0 ρ0 τ u) v
  rwa [long_form, Complex.ofReal_re] at this
end least

/-- The trial that has the least value. -/
noncomputable def bestTurn (α ν ρ τ : ℝ) (v : Bool → ℂ) : ℂ → Bool → ℂ := best (fun z a b => (back * lag α ν ρ τ z * forth) a b) v

/-- **The curved spacetime of waves with both polarizations comes out of the quantum theory.** At each event the length of a vector is observed with the trial that has the least value. Any product of these observables, in any order, multiplies the state by a number at large scales, up to a rest that is small compared with the state. The number is the product of the lengths at the events in the metric `event`. -/
theorem whirl_events (α0 : 0 < α) (ν0 : 0 < ν) {n : ℕ} {r : ℝ} (hr : 1 / 2 < r) (x : Fin n → ℝ × ℝ) (hx : ∀ i, 0 < (x i).1) (v : Fin n → Bool → ℂ) {ord : List (Fin n)} (nd : ord.Nodup) (full : ∀ i, i ∈ ord) (κ : ℝ) :
    (fun c => lengths hr c (fun i => bestTurn α ν (x i).1 (x i).2 (v i)) x ord (Turns.turned α ν c κ) - ((∏ i, long α ν (x i).1 (x i).2 (v i) : ℝ) : ℂ) • Glide.into (Turns.turned α ν c (κ + 2 * r * ord.length))) =o[atTop] Firm.size (Turns.turned α ν) := by
  have h := twisted_events α0 ν0 hr x (fun i => (hx i).ne') (p := fun i => bestTurn α ν (x i).1 (x i).2 (v i)) (fun i a => (best_trial (event_split α0 ν0 (hx i) (x i).2) (v i)).good a) nd full κ
  have e : ∀ i, average (fun a b t => (shape α ν a b t : ℂ)) (bestTurn α ν (x i).1 (x i).2 (v i)) (x i).1 (x i).2 = (long α ν (x i).1 (x i).2 (v i) : ℂ) := fun i => (reached (event_split α0 ν0 (hx i) (x i).2) (v i)).trans (long_form _ _ _)
  simp only [e] at h
  rw [Complex.ofReal_prod]
  exact h

#print axioms eye_small
#print axioms eye_square
#print axioms eye_ne
#print axioms eye_pos
#print axioms eye_parts
#print axioms eye_size
#print axioms tilt_under
#print axioms level_tilt
#print axioms log_derives
#print axioms half_re
#print axioms half_sq
#print axioms half_norm
#print axioms half_zero
#print axioms half_good
#print axioms fourth_sq
#print axioms fourth_norm
#print axioms mold_shape
#print axioms core
#print axioms numbers
#print axioms eye_circle
#print axioms eye_far
#print axioms fourth_far
#print axioms last
#print axioms whirl_cut
#print axioms event_place
#print axioms event_det
#print axioms level_pos
#print axioms event_pos
#print axioms event_split
#print axioms long_form
#print axioms long_nonneg
#print axioms event_least
#print axioms whirl_events
end Whirl
