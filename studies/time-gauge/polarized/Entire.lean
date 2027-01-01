import Tempo
import Derived

/- **The quantum state with both polarizations fixes a spacetime that solves Einstein's equations.** The metric on the axis directions is the least value from the quantum theory. This file puts it together with the function `A` and the function `γ` to a metric in four dimensions, and proves that its Ricci tensor vanishes away from the axis. -/
namespace Entire
open Whirl Twisted Curvature Crosswise Surds Tempo Derived Parted
open Filter Topology
open scoped Matrix

section state
variable {α ν : ℝ} (α0 : 0 < α) (ν0 : 0 < ν)

/-- An entry of the metric as a function of the time and the distance. -/
noncomputable def entry (α ν : ℝ) (a b : Bool) (t r : ℝ) : ℝ := event α ν a b r t

/-- The height `H` and the slope `χ`. -/
noncomputable def height (α ν t r : ℝ) : ℝ := Real.log (entry α ν false false t r)
noncomputable def slope (α ν t r : ℝ) : ℝ := entry α ν false true t r / entry α ν false false t r

theorem entry_symm (α ν t r : ℝ) : entry α ν true false t r = entry α ν false true t r := rfl

include α0 ν0

theorem mid_smooth : Smooth fun t r => mid α ν r t := by
  have β0 : 0 < α + 2 * ν := by positivity
  exact ((wide_smooth β0).div (wide_smooth α0) fun t r hr => (wide_pos α0 hr t).ne').sqrt fun t r hr => (div_pos (wide_pos β0 hr t) (wide_pos α0 hr t)).ne'

theorem over_smooth : Smooth fun t r => wide α r t * wide (α + 2 * ν) r t - r ^ 2 * t ^ 2 :=
  (((wide_smooth α0).mul (wide_smooth (A := α + 2 * ν) (by positivity))).sub ((smooth_far.mul smooth_far).mul (smooth_time.mul smooth_time))).congr fun t r _ => by ring

theorem lean_smooth : Smooth fun t r => lean α ν r t := by
  have β0 : 0 < α + 2 * ν := by positivity
  have n : Smooth fun t r => (wide (α + 2 * ν) r t - wide α r t) * (wide (α + 2 * ν) r t - t ^ 2) :=
    (((wide_smooth β0).sub (wide_smooth α0)).mul ((wide_smooth β0).sub (smooth_time.mul smooth_time))).congr fun t r _ => by ring
  refine (n.div (over_smooth α0 ν0) fun t r hr => (cross_pos α0 ν0 hr t).ne').sqrt fun t r hr => ?_
  obtain ⟨-, -, -, -, O, -, -, -, e, g⟩ := all_pos α0 ν0 hr t
  exact (div_pos (mul_pos g e) O).ne'

theorem skew_smooth : Smooth fun t r => skew α ν r t := by
  have β0 : 0 < α + 2 * ν := by positivity
  have n : Smooth fun t r => (wide (α + 2 * ν) r t - wide α r t) * (wide α r t - r ^ 2) :=
    (((wide_smooth β0).sub (wide_smooth α0)).mul ((wide_smooth α0).sub (smooth_far.mul smooth_far))).congr fun t r _ => by ring
  have pos : ∀ t r, 0 < r → 0 < wide α r t * (wide α r t * wide (α + 2 * ν) r t - r ^ 2 * t ^ 2) := fun t r hr => mul_pos (wide_pos α0 hr t) (cross_pos α0 ν0 hr t)
  refine (n.div ((wide_smooth α0).mul (over_smooth α0 ν0)) fun t r hr => (pos t r hr).ne').sqrt fun t r hr => ?_
  obtain ⟨-, -, -, -, -, f, -, -, -, g⟩ := all_pos α0 ν0 hr t
  exact (div_pos (mul_pos g f) (pos t r hr)).ne'

/-- **The metric is smooth away from the axis.** -/
theorem entry_smooth (a b : Bool) : Smooth (entry α ν a b) := by
  cases a <;> cases b
  · exact ((mid_smooth α0 ν0).add (lean_smooth α0 ν0)).congr fun t r hr => (event_surds α0 ν0 hr t).1
  · exact (smooth_time.mul (skew_smooth α0 ν0)).congr fun t r hr => (event_surds α0 ν0 hr t).2.1
  · exact (smooth_time.mul (skew_smooth α0 ν0)).congr fun t r hr => (event_surds α0 ν0 hr t).2.2.1
  · exact ((mid_smooth α0 ν0).sub (lean_smooth α0 ν0)).congr fun t r hr => (event_surds α0 ν0 hr t).2.2.2

theorem first_ne : ∀ t r, 0 < r → entry α ν false false t r ≠ 0 := fun t _ hr => (event_pos α0 ν0 hr t).1.ne'
theorem height_smooth : Smooth (height α ν) := (entry_smooth α0 ν0 false false).log (first_ne α0 ν0)
theorem slope_smooth : Smooth (slope α ν) := (entry_smooth α0 ν0 false true).div (entry_smooth α0 ν0 false false) (first_ne α0 ν0)

theorem height_two : Two (height α ν) (fun t r => dt (entry α ν false false) t r / entry α ν false false t r) (fun t r => dr (entry α ν false false) t r / entry α ν false false t r) := fun t r hr =>
  ⟨((entry_smooth α0 ν0 false false).two t r hr).1.log (first_ne α0 ν0 t r hr), ((entry_smooth α0 ν0 false false).two t r hr).2.log (first_ne α0 ν0 t r hr)⟩

theorem slope_two : Two (slope α ν) (fun t r => (dt (entry α ν false true) t r * entry α ν false false t r - entry α ν false true t r * dt (entry α ν false false) t r) / entry α ν false false t r ^ 2)
    (fun t r => (dr (entry α ν false true) t r * entry α ν false false t r - entry α ν false true t r * dr (entry α ν false false) t r) / entry α ν false false t r ^ 2) := fun t r hr =>
  ⟨((entry_smooth α0 ν0 false true).two t r hr).1.fun_div ((entry_smooth α0 ν0 false false).two t r hr).1 (first_ne α0 ν0 t r hr), ((entry_smooth α0 ν0 false true).two t r hr).2.fun_div ((entry_smooth α0 ν0 false false).two t r hr).2 (first_ne α0 ν0 t r hr)⟩

theorem height_exp {t r : ℝ} (hr : 0 < r) : Real.exp (2 * height α ν t r) = entry α ν false false t r ^ 2 := by
  rw [height, two_mul, Real.exp_add, Real.exp_log (show 0 < entry α ν false false t r from (event_pos α0 ν0 hr t).1), sq]

theorem entry_det {t r : ℝ} (hr : 0 < r) : entry α ν false false t r * entry α ν true true t r - entry α ν false true t r ^ 2 = 1 := by
  have := event_det α0 ν0 hr t
  rw [sq]
  exact this

/-- The derivatives of the slope, times the square of the first entry. -/
theorem slope_known {t r : ℝ} (hr : 0 < r) : entry α ν false false t r ^ 2 * dt (slope α ν) t r = dt (entry α ν false true) t r * entry α ν false false t r - entry α ν false true t r * dt (entry α ν false false) t r
    ∧ entry α ν false false t r ^ 2 * dr (slope α ν) t r = dr (entry α ν false true) t r * entry α ν false false t r - entry α ν false true t r * dr (entry α ν false false) t r := by
  have n := pow_ne_zero 2 (first_ne α0 ν0 t r hr)
  rw [(((slope_smooth α0 ν0).two t r hr).1.unique (slope_two α0 ν0 t r hr).1), (((slope_smooth α0 ν0).two t r hr).2.unique (slope_two α0 ν0 t r hr).2)]
  exact ⟨mul_div_cancel₀ _ n, mul_div_cancel₀ _ n⟩

theorem height_known {t r : ℝ} (hr : 0 < r) : dt (height α ν) t r = dt (entry α ν false false) t r / entry α ν false false t r ∧ dr (height α ν) t r = dr (entry α ν false false) t r / entry α ν false false t r :=
  ⟨((height_smooth α0 ν0).two t r hr).1.unique (height_two α0 ν0 t r hr).1, ((height_smooth α0 ν0).two t r hr).2.unique (height_two α0 ν0 t r hr).2⟩

/-- The three numbers obey one relation, and so do their rates. -/
theorem three_one {r : ℝ} (hr : 0 < r) (t : ℝ) : mid α ν r t ^ 2 - lean α ν r t ^ 2 - (t * skew α ν r t) ^ 2 = 1 := by
  have h := event_det α0 ν0 hr t
  obtain ⟨a, b, c, d⟩ := event_surds α0 ν0 hr t
  rw [a, b, c, d] at h
  linear_combination h

theorem turn_two : Two (fun t r => t * skew α ν r t) (fun t r => skew α ν r t * (1 + t * skewT (wide α r t) (wide (α + 2 * ν) r t) r t)) (fun t r => skew α ν r t * (t * skewR (wide α r t) (wide (α + 2 * ν) r t) r t)) := fun t r hr => by
  obtain ⟨a, b⟩ := skew_two α0 ν0 t r hr
  exact ⟨((hasDerivAt_id t).fun_mul a).congr_deriv (by simp only [id]; ring), (b.const_mul t).congr_deriv (by ring)⟩

theorem three_rates : ∀ t r, 0 < r →
    (mid α ν r t * (mid α ν r t * midT (wide α r t) (wide (α + 2 * ν) r t) r t) = lean α ν r t * (lean α ν r t * leanT (wide α r t) (wide (α + 2 * ν) r t) r t) + t * skew α ν r t * (skew α ν r t * (1 + t * skewT (wide α r t) (wide (α + 2 * ν) r t) r t)))
    ∧ mid α ν r t * (mid α ν r t * midR (wide α r t) (wide (α + 2 * ν) r t) r t) = lean α ν r t * (lean α ν r t * leanR (wide α r t) (wide (α + 2 * ν) r t) r t) + t * skew α ν r t * (skew α ν r t * (t * skewR (wide α r t) (wide (α + 2 * ν) r t) r t)) := fun t r hr => by
  obtain ⟨a, b⟩ := mid_two α0 ν0 t r hr
  obtain ⟨c, d⟩ := lean_two α0 ν0 t r hr
  obtain ⟨e, f⟩ := turn_two α0 ν0 t r hr
  constructor
  · have h := (((a.fun_pow 2).fun_sub (c.fun_pow 2)).fun_sub (e.fun_pow 2)).unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun s => three_one α0 ν0 hr s))
    push_cast at h
    linear_combination h / 2
  · have h := (((b.fun_pow 2).fun_sub (d.fun_pow 2)).fun_sub (f.fun_pow 2)).unique ((hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds hr] with s hs using three_one α0 ν0 hs t))
    push_cast at h
    linear_combination h / 2

omit α0 ν0 in
/-- A relation between numbers that turns the three numbers into the height and the slope. -/
theorem twin {c x y ca xa ya cb xb yb : ℝ} (one : c ^ 2 - x ^ 2 - y ^ 2 = 1) (da : c * ca = x * xa + y * ya) (db : c * cb = x * xb + y * yb) :
    (ca + xa) * (cb + xb) + (ya * (c + x) - y * (ca + xa)) * (yb * (c + x) - y * (cb + xb)) = (c + x) ^ 2 * (xa * xb + ya * yb - ca * cb) := by
  linear_combination (-((ca + xa) * (cb + xb))) * one + (c + x) * (cb + xb) * da + (c + x) * (ca + xa) * db

/-- The derivatives of the entries. -/
theorem entry_known {t r : ℝ} (hr : 0 < r) :
    dt (entry α ν false false) t r = mid α ν r t * midT (wide α r t) (wide (α + 2 * ν) r t) r t + lean α ν r t * leanT (wide α r t) (wide (α + 2 * ν) r t) r t
    ∧ dr (entry α ν false false) t r = mid α ν r t * midR (wide α r t) (wide (α + 2 * ν) r t) r t + lean α ν r t * leanR (wide α r t) (wide (α + 2 * ν) r t) r t
    ∧ dt (entry α ν false true) t r = skew α ν r t * (1 + t * skewT (wide α r t) (wide (α + 2 * ν) r t) r t)
    ∧ dr (entry α ν false true) t r = skew α ν r t * (t * skewR (wide α r t) (wide (α + 2 * ν) r t) r t) := by
  obtain ⟨a, b⟩ := mid_two α0 ν0 t r hr
  obtain ⟨c, d⟩ := lean_two α0 ν0 t r hr
  obtain ⟨e, f⟩ := turn_two α0 ν0 t r hr
  refine ⟨((a.fun_add c).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).deriv, ((b.fun_add d).congr_of_eventuallyEq ?_).deriv, (e.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).deriv, (f.congr_of_eventuallyEq ?_).deriv⟩
  · exact (event_surds α0 ν0 hr s).1
  · filter_upwards [lt_mem_nhds hr] with s hs using (event_surds α0 ν0 hs t).1
  · exact (event_surds α0 ν0 hr s).2.1
  · filter_upwards [lt_mem_nhds hr] with s hs using (event_surds α0 ν0 hs t).2.1

/-- The squares of the numbers. -/
theorem three_squares {r : ℝ} (hr : 0 < r) (t : ℝ) : mid α ν r t ^ 2 = wide (α + 2 * ν) r t / wide α r t
    ∧ lean α ν r t ^ 2 = (wide (α + 2 * ν) r t - wide α r t) * (wide (α + 2 * ν) r t - t ^ 2) / (wide α r t * wide (α + 2 * ν) r t - r ^ 2 * t ^ 2)
    ∧ skew α ν r t ^ 2 = (wide (α + 2 * ν) r t - wide α r t) * (wide α r t - r ^ 2) / (wide α r t * (wide α r t * wide (α + 2 * ν) r t - r ^ 2 * t ^ 2)) := by
  obtain ⟨u0, v0, P, Q, O, f, -, -, e, g⟩ := all_pos α0 ν0 hr t
  exact ⟨Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)⟩

/-- **The function `γ` obeys its two equations.** -/
theorem tempo_rate : Two (fun t r => tempo α ν r t) (fun t r => r * (dt (height α ν) t r * dr (height α ν) t r + Real.exp (2 * height α ν t r) * (dt (slope α ν) t r * dr (slope α ν) t r)))
    (fun t r => r / 2 * (dt (height α ν) t r ^ 2 + dr (height α ν) t r ^ 2 + Real.exp (2 * height α ν t r) * (dt (slope α ν) t r ^ 2 + dr (slope α ν) t r ^ 2))) := fun t r hr => by
  obtain ⟨a, b⟩ := tempo_two α0 ν0 t r hr
  obtain ⟨u0, -, P, Q, O, -, -, -, -, -⟩ := all_pos α0 ν0 hr t
  have n := first_ne α0 ν0 t r hr
  obtain ⟨h1, h2⟩ := height_known α0 ν0 (t := t) hr
  obtain ⟨s1, s2⟩ := slope_known α0 ν0 (t := t) hr
  obtain ⟨e1, e2, e3, e4⟩ := entry_known α0 ν0 (t := t) hr
  obtain ⟨m, l, k⟩ := three_squares α0 ν0 hr t
  obtain ⟨da, db⟩ := three_rates α0 ν0 t r hr
  have one := three_one α0 ν0 hr t
  have f1 : entry α ν false false t r = mid α ν r t + lean α ν r t := (event_surds α0 ν0 hr t).1
  have f2 : entry α ν false true t r = t * skew α ν r t := (event_surds α0 ν0 hr t).2.1
  have tt := twin one da db
  have ta := twin one da da
  have tb := twin one db db
  simp only [← f1, ← f2] at tt ta tb
  rw [← e1, ← e2] at tt
  rw [← e1] at ta
  rw [← e2] at tb
  have st := s1.symm
  have sr := s2.symm
  rw [e3] at st
  rw [e4] at sr
  rw [st, sr] at tt
  rw [st] at ta
  rw [sr] at tb
  constructor
  · refine a.congr_deriv ?_
    simp only [height_exp α0 ν0 hr, h1, h2]
    rw [time_equation u0.ne' P.ne' Q.ne' O.ne', ← m, ← l, ← k]
    congr 1
    refine mul_left_cancel₀ (pow_ne_zero 2 n) ?_
    field_simp
    linear_combination -tt
  · refine b.congr_deriv ?_
    simp only [height_exp α0 ν0 hr, h1, h2]
    rw [space_equation u0.ne' P.ne' Q.ne' O.ne', ← m, ← l, ← k]
    congr 1
    refine mul_left_cancel₀ (pow_ne_zero 2 n) ?_
    field_simp
    linear_combination -ta - tb

omit α0 ν0 in
/-- The potential in the old directions. -/
noncomputable def store (α ν ρ τ : ℝ) : Matrix Bool Bool ℂ := back * pot α ν ρ τ * forth

omit α0 ν0 in
theorem turn_derives {F : ℝ → Matrix Bool Bool ℂ} {F' : Matrix Bool Bool ℂ} {s : ℝ} (h : Derives F F' s) : Derives (fun s => back * F s * forth) (back * F' * forth) s := fun a b => by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun d _ => (HasDerivAt.fun_sum (u := Finset.univ) fun e _ => (h e d).const_mul (back a e)).mul_const (forth d b)
  exact this.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp only [Matrix.mul_apply])

omit α0 ν0 in
/-- Two equations between matrices of which one is real, for the first column. -/
theorem column {g : Matrix Bool Bool ℂ} {G K D : Bool → Bool → ℝ} {k d : Matrix Bool Bool ℂ} (hg : ∀ a b, g a b = G a b) (hK : ∀ a b, (k a b).re = K a b) (hD : ∀ a b, d a b = D a b) (h : g * k = d) (a : Bool) : G a true * K true false + G a false * K false false = D a false := by
  have := congrArg Complex.re (congrFun (congrFun h a) false)
  rw [Matrix.mul_apply, Fintype.sum_bool, hg, hg, hD, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hK, hK, Complex.ofReal_re] at this
  exact this

/-- **The potential and the metric.** The derivatives of the first column of the potential, from the entries of the metric. -/
theorem store_two {t r : ℝ} (hr : 0 < r) : HasDerivAt (fun s => (store α ν r s false false).re) (entry α ν true true t r * dr (entry α ν false false) t r - entry α ν false true t r * dr (entry α ν false true) t r) t
    ∧ HasDerivAt (fun s => (store α ν r s true false).re) (entry α ν false false t r * dr (entry α ν false true) t r - entry α ν false true t r * dr (entry α ν false false) t r) t
    ∧ HasDerivAt (fun s => s * (store α ν s t false false).re) (r * (entry α ν true true t r * dt (entry α ν false false) t r - entry α ν false true t r * dt (entry α ν false true) t r)) r
    ∧ HasDerivAt (fun s => s * (store α ν s t true false).re) (r * (entry α ν false false t r * dt (entry α ν false true) t r - entry α ν false true t r * dt (entry α ν false false) t r)) r := by
  obtain ⟨Kτ, Kρ, gτ, gρ, k1, k2, g1, g2, e1, e2⟩ := place_potential α0 ν0 hr t
  have K1 := turn_derives k1
  have K2 := turn_derives k2
  have G1 := turn_derives g1
  have G2 := turn_derives g2
  have hg : ∀ a b, (back * place α ν r t * forth) a b = (entry α ν a b t r : ℂ) := fun a b => event_place α ν r t a b
  have d1 : ∀ a b, (back * gτ * forth) a b = (dt (entry α ν a b) t r : ℂ) := fun a b => by
    refine (G1 a b).unique (((entry_smooth α0 ν0 a b).two t r hr).1.ofReal_comp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    exact event_place α ν r s a b
  have d2 : ∀ a b, (back * gρ * forth) a b = (dr (entry α ν a b) t r : ℂ) := fun a b => by
    refine (G2 a b).unique (((entry_smooth α0 ν0 a b).two t r hr).2.ofReal_comp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    exact event_place α ν s t a b
  have E1 : (back * place α ν r t * forth) * (back * Kτ * forth) = back * gρ * forth := by
    rw [← e1]
    calc _ = back * place α ν r t * (forth * back) * Kτ * forth := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [forth_back, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have E2 : (back * place α ν r t * forth) * ((r : ℂ) • (back * Kρ * forth) + store α ν r t) = (r : ℂ) • (back * gτ * forth) := by
    have : (back * place α ν r t * forth) * ((r : ℂ) • (back * Kρ * forth) + store α ν r t) = back * ((r : ℂ) • (place α ν r t * Kρ) + place α ν r t * pot α ν r t) * forth := by
      calc _ = (r : ℂ) • (back * place α ν r t * (forth * back) * Kρ * forth) + back * place α ν r t * (forth * back) * pot α ν r t * forth := by
            rw [store, Matrix.mul_add, Matrix.mul_smul]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [forth_back, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
    rw [this, e2, Matrix.mul_smul, Matrix.smul_mul]
  have c1 := column (K := fun a b => ((back * Kτ * forth) a b).re) hg (fun _ _ => rfl) d2 E1
  have c2 := column (K := fun a b => (((r : ℂ) • (back * Kρ * forth) + store α ν r t) a b).re) (D := fun a b => r * dt (entry α ν a b) t r) hg (fun _ _ => rfl) (fun a b => by rw [Matrix.smul_apply, d1, smul_eq_mul, Complex.ofReal_mul]) E2
  have one := entry_det α0 ν0 hr (t := t)
  have x1 := c1 false
  have x2 := c1 true
  have y1 := c2 false
  have y2 := c2 true
  simp only [entry_symm] at x1 x2 y1 y2
  have re : ∀ a b, (((r : ℂ) • (back * Kρ * forth) + store α ν r t) a b).re = r * ((back * Kρ * forth) a b).re + (store α ν r t a b).re := fun a b => by
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  rw [re, re] at y1 y2
  have same : dt (entry α ν true false) t r = dt (entry α ν false true) t r ∧ dr (entry α ν true false) t r = dr (entry α ν false true) t r := ⟨rfl, rfl⟩
  rw [same.1] at y2
  rw [same.2] at x2
  have part : ∀ {f : ℝ → ℂ} {f' : ℂ} {s : ℝ}, HasDerivAt f f' s → HasDerivAt (fun s => (f s).re) f'.re s := fun h => Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h
  refine ⟨(part (K1 false false)).congr_deriv ?_, (part (K1 true false)).congr_deriv ?_, ((hasDerivAt_id r).fun_mul (part (K2 false false))).congr_deriv ?_, ((hasDerivAt_id r).fun_mul (part (K2 true false))).congr_deriv ?_⟩
  · linear_combination entry α ν true true t r * x1 - entry α ν false true t r * x2 - ((back * Kτ * forth) false false).re * one
  · linear_combination entry α ν false false t r * x2 - entry α ν false true t r * x1 - ((back * Kτ * forth) true false).re * one
  · simp only [id]
    change 1 * (store α ν r t false false).re + r * ((back * Kρ * forth) false false).re = _
    linear_combination entry α ν true true t r * y1 - entry α ν false true t r * y2 - (r * ((back * Kρ * forth) false false).re + (store α ν r t false false).re) * one
  · simp only [id]
    change 1 * (store α ν r t true false).re + r * ((back * Kρ * forth) true false).re = _
    linear_combination entry α ν false false t r * y2 - entry α ν false true t r * y1 - (r * ((back * Kρ * forth) true false).re + (store α ν r t true false).re) * one

omit α0 ν0 in
/-- **The function `A`** that ties the angle to the length along the axis, and the other potential. -/
noncomputable def twist (α ν t r : ℝ) : ℝ := r * (store α ν r t true false).re
omit α0 ν0 in
noncomputable def other (α ν t r : ℝ) : ℝ := r * (store α ν r t false false).re

/-- **The first equations hold for the metric from the quantum state.** -/
theorem first : First (height α ν) (slope α ν) (twist α ν) (other α ν) fun t r => tempo α ν r t where
  height := height_smooth α0 ν0
  slope := slope_smooth α0 ν0
  rate := tempo_rate α0 ν0
  shift t r hr := by
    obtain ⟨-, a, -, b⟩ := store_two α0 ν0 (t := t) hr
    obtain ⟨s1, s2⟩ := slope_known α0 ν0 (t := t) hr
    refine ⟨(a.const_mul r).congr_deriv ?_, b.congr_deriv ?_⟩
    · simp only [shiftT]
      rw [height_exp α0 ν0 hr]
      linear_combination -r * s2
    · simp only [shiftR]
      rw [height_exp α0 ν0 hr]
      linear_combination -r * s1
  other t r hr := by
    obtain ⟨a, -, b, -⟩ := store_two α0 ν0 (t := t) hr
    obtain ⟨s1, s2⟩ := slope_known α0 ν0 (t := t) hr
    obtain ⟨h1, h2⟩ := height_known α0 ν0 (t := t) hr
    have one := entry_det α0 ν0 hr (t := t)
    have n := first_ne α0 ν0 t r hr
    refine ⟨(a.const_mul r).congr_deriv ?_, b.congr_deriv ?_⟩
    · simp only [shiftT]
      rw [height_exp α0 ν0 hr, h2, mul_assoc r, s2, slope]
      field_simp
      linear_combination dr (entry α ν false false) t r * one
    · simp only [shiftR]
      rw [height_exp α0 ν0 hr, h1, mul_assoc r, s1, slope]
      field_simp
      linear_combination dt (entry α ν false false) t r * one

/-- **The spacetime.** Its metric is `e^H (e^γ (-dτ² + dρ²) + ρ² dφ²) + e^{-H} (dz + A dφ)²`. -/
noncomputable def spacetime (α ν : ℝ) : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := (parts (height α ν) (slope α ν) (twist α ν) fun t r => tempo α ν r t).metric

/-- **The spacetime with both polarizations solves Einstein's equations.** Its Ricci tensor vanishes at every event away from the axis. -/
theorem vacuum (j k : Fin 4) (x : Fin 4 → ℝ) (hx : 0 < x 1) : ricci (spacetime α ν) j k x = 0 := (first α0 ν0).empty j k x hx
end state

#print axioms entry_symm
#print axioms mid_smooth
#print axioms over_smooth
#print axioms lean_smooth
#print axioms skew_smooth
#print axioms entry_smooth
#print axioms first_ne
#print axioms height_smooth
#print axioms slope_smooth
#print axioms height_two
#print axioms slope_two
#print axioms height_exp
#print axioms entry_det
#print axioms slope_known
#print axioms height_known
#print axioms three_one
#print axioms turn_two
#print axioms three_rates
#print axioms twin
#print axioms entry_known
#print axioms three_squares
#print axioms tempo_rate
#print axioms turn_derives
#print axioms column
#print axioms store_two
#print axioms first
#print axioms vacuum
end Entire
