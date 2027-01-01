import Whirl
import Crosswise

/- **The geometry with both polarizations as square roots.** For each length `A` let `u` be the larger solution of `(u - ρ²)(u - τ²) = A² u`. With the two numbers `u` for `α` and `v` for `β = α + 2 ν` the metric at every event is written down without complex numbers. It is smooth away from the axis. -/
namespace Surds
open Whirl Twisted Curvature Crosswise
open scoped ComplexConjugate

/-- The larger solution of the quadratic equation. -/
noncomputable def wide (A ρ τ : ℝ) : ℝ := (ρ ^ 2 + τ ^ 2 + A ^ 2 + √((ρ ^ 2 + τ ^ 2 + A ^ 2) ^ 2 - 4 * ρ ^ 2 * τ ^ 2)) / 2

section one
variable {A ρ : ℝ} (A0 : 0 < A) (ρ0 : 0 < ρ) (τ : ℝ)
include A0

theorem inner_pos (ρ : ℝ) : 0 < (ρ ^ 2 + τ ^ 2 + A ^ 2) ^ 2 - 4 * ρ ^ 2 * τ ^ 2 := by
  have : (ρ ^ 2 + τ ^ 2 + A ^ 2) ^ 2 - 4 * ρ ^ 2 * τ ^ 2 = ((ρ - τ) ^ 2 + A ^ 2) * ((ρ + τ) ^ 2 + A ^ 2) := by ring
  rw [this]
  positivity

theorem wide_square (ρ : ℝ) : (wide A ρ τ - ρ ^ 2) * (wide A ρ τ - τ ^ 2) = A ^ 2 * wide A ρ τ := by
  have h := Real.sq_sqrt (inner_pos A0 τ ρ).le
  rw [wide]
  linear_combination (1 / 4 : ℝ) * h

include ρ0

theorem wide_far : ρ ^ 2 < wide A ρ τ := by
  have h : ρ ^ 2 - τ ^ 2 - A ^ 2 < √((ρ ^ 2 + τ ^ 2 + A ^ 2) ^ 2 - 4 * ρ ^ 2 * τ ^ 2) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have : 0 < A ^ 2 * ρ ^ 2 := by positivity
    nlinarith
  rw [wide]
  linarith

theorem wide_pos : 0 < wide A ρ τ := (by positivity : 0 < ρ ^ 2).trans (wide_far A0 ρ0 τ)

theorem wide_late : τ ^ 2 < wide A ρ τ := by
  have h := wide_square A0 τ ρ
  have a := sub_pos.mpr (wide_far A0 ρ0 τ)
  have b : 0 < A ^ 2 * wide A ρ τ := mul_pos (by positivity) (wide_pos A0 ρ0 τ)
  rw [← h] at b
  exact sub_pos.mp ((mul_pos_iff_of_pos_left a).mp b)

theorem wide_over : 0 < wide A ρ τ ^ 2 - ρ ^ 2 * τ ^ 2 := by
  have a := wide_far A0 ρ0 τ
  have b := wide_late A0 ρ0 τ
  nlinarith [sq_nonneg τ, sq_nonneg ρ]

/-- The solution is the only one above the square of the distance. -/
theorem wide_unique {w : ℝ} (h : (w - ρ ^ 2) * (w - τ ^ 2) = A ^ 2 * w) (hw : ρ ^ 2 < w) : wide A ρ τ = w := by
  have w0 : 0 < w := (by positivity : 0 < ρ ^ 2).trans hw
  have late : τ ^ 2 < w := by
    have b : 0 < A ^ 2 * w := by positivity
    rw [← h] at b
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (sub_pos.mpr hw)).mp b)
  have big : 0 ≤ 2 * w - (ρ ^ 2 + τ ^ 2 + A ^ 2) := by
    have : 0 < (2 * w - (ρ ^ 2 + τ ^ 2 + A ^ 2)) * w := by nlinarith [sq_nonneg τ, sq_nonneg ρ]
    exact (pos_of_mul_pos_left this w0.le).le
  have e : (ρ ^ 2 + τ ^ 2 + A ^ 2) ^ 2 - 4 * ρ ^ 2 * τ ^ 2 = (2 * w - (ρ ^ 2 + τ ^ 2 + A ^ 2)) ^ 2 := by linear_combination -4 * h
  rw [wide, e, Real.sqrt_sq big]
  ring

/-- **The solution and the point in the disc.** -/
theorem wide_eye : wide A ρ τ = ρ ^ 2 * (1 + ‖eye A ρ τ‖ ^ 2) ^ 2 / (4 * ‖eye A ρ τ‖ ^ 2) := by
  have h := eye_size A0 ρ0 τ
  have s0 := eye_pos A0 ρ0 τ
  have s1 := eye_small (ρ := ρ) A0 τ
  set s := ‖eye A ρ τ‖
  have p : 0 < 1 - s ^ 2 := by nlinarith
  refine wide_unique A0 ρ0 τ ?_ ?_
  · rw [h]
    field_simp
    ring
  · have : ρ ^ 2 * (1 + s ^ 2) ^ 2 / (4 * s ^ 2) - ρ ^ 2 = ρ ^ 2 * (1 - s ^ 2) ^ 2 / (4 * s ^ 2) := by
      field_simp
      ring
    have q : 0 < ρ ^ 2 * (1 - s ^ 2) ^ 2 / (4 * s ^ 2) := by positivity
    linarith
omit ρ0

theorem wide_smooth : Smooth fun t r => wide A r t := by
  have sum : Smooth fun t r => r * r + t * t + A * A := ((smooth_far.mul smooth_far).add (smooth_time.mul smooth_time)).add (smooth_const _)
  have inner : Smooth fun t r => (r * r + t * t + A * A) * (r * r + t * t + A * A) - 4 * (r * r * (t * t)) := (sum.mul sum).sub ((smooth_const 4).mul ((smooth_far.mul smooth_far).mul (smooth_time.mul smooth_time)))
  refine ((sum.add (inner.sqrt fun t r _ => ?_)).mul (smooth_const (1 / 2))).congr fun t r _ => ?_
  · have := (inner_pos A0 t r).ne'
    intro e
    refine this ?_
    linear_combination e
  · rw [wide, show (r * r + t * t + A * A) * (r * r + t * t + A * A) - 4 * (r * r * (t * t)) = (r ^ 2 + t ^ 2 + A ^ 2) ^ 2 - 4 * r ^ 2 * t ^ 2 by ring]
    ring

/-- The derivatives of the solution. -/
theorem wide_two : Two (fun t r => wide A r t) (fun t r => 2 * t * wide A r t * (wide A r t - r ^ 2) / (wide A r t ^ 2 - r ^ 2 * t ^ 2)) (fun t r => 2 * r * wide A r t * (wide A r t - t ^ 2) / (wide A r t ^ 2 - r ^ 2 * t ^ 2)) := fun t r hr => by
  obtain ⟨a, b⟩ := (wide_smooth A0).two t r hr
  have o := (wide_over A0 hr t).ne'
  have w := (wide_pos A0 hr t).ne'
  have sq := wide_square A0 t r
  constructor
  · refine a.congr_deriv ?_
    have l := (a.sub_const (r ^ 2)).fun_mul (a.fun_sub (hasDerivAt_pow 2 t))
    have k := l.unique ((a.const_mul (A ^ 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => wide_square A0 s r))
    rw [eq_div_iff o]
    push_cast at k
    linear_combination wide A r t * k - dt (fun t r => wide A r t) t r * sq
  · refine b.congr_deriv ?_
    have l := (b.fun_sub (hasDerivAt_pow 2 r)).fun_mul (b.sub_const (t ^ 2))
    have k := l.unique ((b.const_mul (A ^ 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => wide_square A0 t s))
    rw [eq_div_iff o]
    push_cast at k
    linear_combination wide A r t * k - dr (fun t r => wide A r t) t r * sq
end one

section two
variable {α ν ρ : ℝ} (α0 : 0 < α) (ν0 : 0 < ν) (ρ0 : 0 < ρ) (τ : ℝ)

/-- The three numbers of the metric. -/
noncomputable def mid (α ν ρ τ : ℝ) : ℝ := √(wide (α + 2 * ν) ρ τ / wide α ρ τ)
noncomputable def lean (α ν ρ τ : ℝ) : ℝ := √((wide (α + 2 * ν) ρ τ - wide α ρ τ) * (wide (α + 2 * ν) ρ τ - τ ^ 2) / (wide α ρ τ * wide (α + 2 * ν) ρ τ - ρ ^ 2 * τ ^ 2))
noncomputable def skew (α ν ρ τ : ℝ) : ℝ := √((wide (α + 2 * ν) ρ τ - wide α ρ τ) * (wide α ρ τ - ρ ^ 2) / (wide α ρ τ * (wide α ρ τ * wide (α + 2 * ν) ρ τ - ρ ^ 2 * τ ^ 2)))

include α0 ν0

theorem wide_grows (ρ : ℝ) : wide α ρ τ < wide (α + 2 * ν) ρ τ := by
  have h : α ^ 2 < (α + 2 * ν) ^ 2 := by nlinarith
  have k : (ρ ^ 2 + τ ^ 2 + α ^ 2) ^ 2 - 4 * ρ ^ 2 * τ ^ 2 ≤ (ρ ^ 2 + τ ^ 2 + (α + 2 * ν) ^ 2) ^ 2 - 4 * ρ ^ 2 * τ ^ 2 := by
    have : (ρ ^ 2 + τ ^ 2 + α ^ 2) ^ 2 ≤ (ρ ^ 2 + τ ^ 2 + (α + 2 * ν) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith
  have := Real.sqrt_le_sqrt k
  rw [wide, wide]
  linarith

include ρ0

theorem cross_pos : 0 < wide α ρ τ * wide (α + 2 * ν) ρ τ - ρ ^ 2 * τ ^ 2 := by
  have a := wide_over α0 ρ0 τ
  have b := wide_grows α0 ν0 τ ρ
  have c := wide_pos α0 ρ0 τ
  nlinarith

omit ρ0 in
/-- The two solutions differ by the strength. -/
theorem force_wide : force α ν ^ 2 * (wide α ρ τ * wide (α + 2 * ν) ρ τ) = (wide (α + 2 * ν) ρ τ - wide α ρ τ) * (wide α ρ τ * wide (α + 2 * ν) ρ τ - ρ ^ 2 * τ ^ 2) := by
  have a := wide_square α0 τ ρ
  have b := wide_square (A := α + 2 * ν) (by positivity) τ ρ
  rw [force, Real.sq_sqrt (by nlinarith)]
  linear_combination wide (α + 2 * ν) ρ τ * a - wide α ρ τ * b

theorem level_mid : level α ν ρ τ = mid α ν ρ τ := by
  have a := wide_eye α0 ρ0 τ
  have b := wide_eye (A := α + 2 * ν) (by positivity) ρ0 τ
  have a0 := eye_pos α0 ρ0 τ
  have b0 := eye_pos (A := α + 2 * ν) (by positivity) ρ0 τ
  have l0 := level_pos α0 ν0 ρ0 τ
  rw [mid, a, b, ← Real.sqrt_sq l0.le, level]
  congr 1
  field_simp

/-- The two parts of the tilt. -/
theorem tilt_parts : ∃ w : ℝ, 0 < w ∧ w ^ 2 * (wide α ρ τ * (wide (α + 2 * ν) ρ τ - τ ^ 2)) = wide α ρ τ - ρ ^ 2 ∧ 0 < (tilt α ν ρ τ).re ∧ -(tilt α ν ρ τ).im = τ * w * (tilt α ν ρ τ).re := by
  have β0 : 0 < α + 2 * ν := by positivity
  have a := wide_eye α0 ρ0 τ
  have b := wide_eye β0 ρ0 τ
  have a0 := eye_pos α0 ρ0 τ
  have b0 := eye_pos β0 ρ0 τ
  have a1 := eye_small (ρ := ρ) α0 τ
  have b1 := eye_small (ρ := ρ) β0 τ
  have sq := wide_square β0 τ ρ
  have v0 := sub_pos.mpr (wide_late β0 ρ0 τ)
  have v1 := sub_pos.mpr (wide_far β0 ρ0 τ)
  obtain ⟨x, y⟩ := eye_parts (ρ := ρ) β0 τ
  have under := tilt_under α0 ν0 ρ0 τ
  have f0 : 0 < force α ν := Real.sqrt_pos.mpr (by nlinarith)
  have h : tilt α ν ρ τ * (ρ * (conj (eye (α + 2 * ν) ρ τ) - ‖eye α ρ τ‖ ^ 2 * eye (α + 2 * ν) ρ τ)) = 2 * Complex.I * force α ν * ‖eye α ρ τ‖ * ‖eye (α + 2 * ν) ρ τ‖ := div_mul_cancel₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr ρ0.ne') under)
  set s := ‖eye α ρ τ‖
  set t := ‖eye (α + 2 * ν) ρ τ‖
  set z := eye (α + 2 * ν) ρ τ
  set η := tilt α ν ρ τ
  have p : 0 < 1 - s ^ 2 := by nlinarith
  have q : 0 < 1 - t ^ 2 := by nlinarith
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  rw [show (s : ℂ) ^ 2 = ((s ^ 2 : ℝ) : ℂ) by push_cast; rfl] at hr hi
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat] at hr hi
  have ex : z.re = -2 * τ * t ^ 2 / (ρ * (1 + t ^ 2)) := by rw [eq_div_iff (by positivity)]; linarith
  have ey : z.im = -2 * (α + 2 * ν) * t ^ 2 / (ρ * (1 - t ^ 2)) := by rw [eq_div_iff (by positivity)]; linarith
  obtain ⟨w, we⟩ : ∃ w, w = (1 - t ^ 2) * (1 - s ^ 2) / ((α + 2 * ν) * (1 + t ^ 2) * (1 + s ^ 2)) := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [we]; positivity
  have im0 : z.im < 0 := by
    rw [ey]
    exact div_neg_of_neg_of_pos (by have : 0 < (α + 2 * ν) * t ^ 2 := by positivity
                                    linarith) (by positivity)
  have ratio : z.re * (1 - s ^ 2) = τ * w * (z.im * (1 + s ^ 2)) := by
    rw [ex, ey, we]
    field_simp
  have line : -η.im = τ * w * η.re := by
    have m : (z.im * (1 + s ^ 2)) * ρ ≠ 0 := mul_ne_zero (mul_ne_zero im0.ne (by positivity)) ρ0.ne'
    refine mul_right_cancel₀ m ?_
    linear_combination -hr + ρ * η.re * ratio
  refine ⟨w, w0, ?_, ?_, line⟩
  · have e1 : (wide (α + 2 * ν) ρ τ - τ ^ 2) = (α + 2 * ν) ^ 2 * wide (α + 2 * ν) ρ τ / (wide (α + 2 * ν) ρ τ - ρ ^ 2) := by
      rw [eq_div_iff v1.ne', ← sq]
      ring
    have e2 : wide (α + 2 * ν) ρ τ - ρ ^ 2 = ρ ^ 2 * (1 - t ^ 2) ^ 2 / (4 * t ^ 2) := by
      rw [b]
      field_simp
      ring
    rw [e1, e2, a, b, we]
    field_simp
    ring
  · have m : η.re * ((1 + (τ * w) ^ 2) * (-(z.im * (1 + s ^ 2)) * ρ)) = 2 * force α ν * s * t := by
      linear_combination hi + ρ * τ * w * z.im * (1 + s ^ 2) * line - ρ * η.im * ratio
    have pos : 0 < (1 + (τ * w) ^ 2) * (-(z.im * (1 + s ^ 2)) * ρ) := by
      have : 0 < -z.im := by linarith
      have : 0 < -(z.im * (1 + s ^ 2)) := by rw [← neg_mul]; positivity
      positivity
    refine (pos_iff_pos_of_mul_pos ?_).mpr pos
    rw [m]
    positivity

/-- **The metric without complex numbers.** -/
theorem event_surds : event α ν false false ρ τ = mid α ν ρ τ + lean α ν ρ τ ∧ event α ν false true ρ τ = τ * skew α ν ρ τ ∧ event α ν true false ρ τ = τ * skew α ν ρ τ ∧ event α ν true true ρ τ = mid α ν ρ τ - lean α ν ρ τ := by
  have β0 : 0 < α + 2 * ν := by positivity
  obtain ⟨w, w0, hw, x0, line⟩ := tilt_parts α0 ν0 ρ0 τ
  have one := level_tilt α0 ν0 ρ0 τ
  have lm := level_mid α0 ν0 ρ0 τ
  have u0 := wide_pos α0 ρ0 τ
  have v0 := wide_pos β0 ρ0 τ
  have v1 := sub_pos.mpr (wide_late β0 ρ0 τ)
  have o := cross_pos α0 ν0 ρ0 τ
  have m2 : mid α ν ρ τ ^ 2 = wide (α + 2 * ν) ρ τ / wide α ρ τ := Real.sq_sqrt (by positivity)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, lm, m2] at one
  set u := wide α ρ τ
  set v := wide (α + 2 * ν) ρ τ
  set x := (tilt α ν ρ τ).re
  set y := (tilt α ν ρ τ).im
  have hx : x ^ 2 = (v - u) * (v - τ ^ 2) / (u * v - ρ ^ 2 * τ ^ 2) := by
    rw [eq_div_iff o.ne']
    have one' : v - u * x ^ 2 - u * y ^ 2 = u := by
      field_simp at one
      linear_combination one
    have ly : y ^ 2 = τ ^ 2 * w ^ 2 * x ^ 2 := by linear_combination (y - τ * w * x) * (-1) * line
    rw [ly] at one'
    linear_combination -(v - τ ^ 2) * one' - τ ^ 2 * x ^ 2 * hw
  have l : lean α ν ρ τ = x := by
    rw [lean, ← hx, Real.sqrt_sq x0.le]
  have s : skew α ν ρ τ = w * x := by
    rw [skew, ← Real.sqrt_sq (by positivity : 0 ≤ w * x)]
    congr 1
    have o' := o.ne'
    rw [mul_pow, hx, div_eq_iff (by positivity)]
    generalize u * v - ρ ^ 2 * τ ^ 2 = O at o'
    field_simp
    linear_combination -(v - u) * hw
  simp only [event, lm, l, s]
  refine ⟨rfl, ?_, ?_, rfl⟩ <;> linear_combination line
end two

#print axioms inner_pos
#print axioms wide_square
#print axioms wide_far
#print axioms wide_pos
#print axioms wide_late
#print axioms wide_over
#print axioms wide_unique
#print axioms wide_eye
#print axioms wide_smooth
#print axioms wide_two
#print axioms wide_grows
#print axioms cross_pos
#print axioms force_wide
#print axioms level_mid
#print axioms tilt_parts
#print axioms event_surds
end Surds
