import Least

/- **The curved spacetime away from the axis.** On the axis the logarithm of the metric of the pulse is a sum of terms `Re 2ν/(ζ + iτ)`. Away from the axis it is the sum of the terms `Re 2ν/√((ζ + iτ)² + ρ²)`. This file proves that this function obeys the equation for cylinder waves, that it has the right values on the axis, and that the metric built from it is the least value of `Least`. -/
namespace Pulses
open Weber Firm Fleet Least
open Filter Topology
open scoped ComplexConjugate Real

/-- The square of the complex distance of an event from the source at `ζ`. -/
noncomputable def reach (ζ ρ τ : ℂ) : ℂ := (ζ + τ * Complex.I) ^ 2 + ρ ^ 2

/-- The complex distance. -/
noncomputable def root (ζ ρ τ : ℂ) : ℂ := reach ζ ρ τ ^ (2⁻¹ : ℂ)

/-- The logarithm of the metric at the distance `ρ` and the time `τ`. -/
noncomputable def height (L : List (ℂ × ℝ)) (ρ τ : ℝ) : ℝ := (L.map fun p => 2 * p.2 * ((root p.1 ρ τ)⁻¹).re).sum

variable {ζ : ℂ} (hζ : 0 < ζ.re) (ρ τ : ℝ)
include hζ

theorem tilt_re : 0 < (ζ + τ * Complex.I).re := by simpa using hζ

theorem reach_slit : reach ζ ρ τ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, reach]
  have re : ((ζ + τ * Complex.I) ^ 2 + (ρ : ℂ) ^ 2).re = ζ.re ^ 2 - (ζ.im + τ) ^ 2 + ρ ^ 2 := by simp [pow_two]
  have im : ((ζ + τ * Complex.I) ^ 2 + (ρ : ℂ) ^ 2).im = 2 * ζ.re * (ζ.im + τ) := by simp [pow_two]; ring
  rw [re, im]
  by_cases h : ζ.im + τ = 0
  · left
    rw [h]
    linarith [pow_pos hζ 2, sq_nonneg ρ]
  · right
    exact mul_ne_zero (mul_ne_zero two_ne_zero hζ.ne') h

omit hζ in
theorem root_sq : root ζ ρ τ ^ 2 = (ζ + τ * Complex.I) ^ 2 + (ρ : ℂ) ^ 2 := by
  have := Complex.cpow_nat_inv_pow (reach ζ ρ τ) two_ne_zero
  rw [Nat.cast_ofNat] at this
  exact this

theorem root_re : 0 < (root ζ ρ τ).re := by
  have s := reach_slit hζ ρ τ
  rw [root, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero s), Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have e : (Complex.log (reach ζ ρ τ) * 2⁻¹).im = Complex.arg (reach ζ ρ τ) / 2 := by
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.im_mul_ofReal, Complex.log_im]
    ring
  have a := Complex.neg_pi_lt_arg (reach ζ ρ τ)
  have b := lt_of_le_of_ne (Complex.arg_le_pi (reach ζ ρ τ)) (Complex.mem_slitPlane_iff_arg.mp s).1
  rw [e]
  constructor <;> linarith

theorem sum_ne : ζ + τ * Complex.I + root ζ ρ τ ≠ 0 := fun h => by
  have := congrArg Complex.re h
  rw [Complex.add_re, Complex.zero_re] at this
  linarith [tilt_re hζ τ, root_re hζ ρ τ]

theorem root_ne : root ζ ρ τ ≠ 0 := fun h => by
  have := root_re hζ ρ τ
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this

/-- On the axis the complex distance is the complex time. -/
theorem root_axis : root ζ (0 : ℝ) τ = ζ + τ * Complex.I := by
  rw [root, reach, Complex.ofReal_zero, zero_pow two_ne_zero, add_zero]
  exact Complex.sq_cpow_two_inv (tilt_re hζ τ)

omit hζ in
/-- The place inside the unit disc that belongs to the event and to the source. -/
noncomputable def spot (ζ : ℂ) (ρ τ : ℝ) : ℂ := -(ρ * Complex.I) / (ζ + τ * Complex.I + root ζ ρ τ)

theorem spot_small : ‖spot ζ ρ τ‖ < 1 := by
  let w := ζ + τ * Complex.I
  let R := root ζ ρ τ
  have wr : 0 < w.re := tilt_re hζ τ
  have Rr : 0 < R.re := root_re hζ ρ τ
  have sq : R ^ 2 = w ^ 2 + (ρ : ℂ) ^ 2 := root_sq ρ τ
  have re := congrArg Complex.re sq
  have im := congrArg Complex.im sq
  simp [pow_two] at re im
  have im' : R.re * R.im = w.re * w.im := by linarith
  have big : ρ ^ 2 < ‖w + R‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    have k : 0 ≤ w.im * R.im := by
      have : R.re * (w.im * R.im) = w.re * w.im ^ 2 := by
        calc _ = w.im * (R.re * R.im) := by ring
          _ = _ := by rw [im']; ring
      have h : 0 ≤ R.re * (w.im * R.im) := by rw [this]; positivity
      exact nonneg_of_mul_nonneg_right h Rr
    have k2 : 0 < w.re * R.re := mul_pos wr Rr
    have im2 : R.re ^ 2 * R.im ^ 2 = w.re ^ 2 * w.im ^ 2 := by rw [← mul_pow, im', mul_pow]
    nlinarith [sq_nonneg w.im, sq_nonneg R.im, sq_nonneg w.re, sq_nonneg R.re]
  rw [spot, norm_div, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, div_lt_one (norm_pos_iff.mpr (sum_ne hζ ρ τ)), Real.norm_eq_abs]
  exact abs_lt_of_sq_lt_sq big (norm_nonneg _)

omit hζ in
theorem away {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) {a : ℂ} (ha : ‖a‖ < 1) : 1 - a * z ≠ 0 := fun h => by
  have e : a * z = 1 := (sub_eq_zero.mp h).symm
  have n := congrArg norm e
  rw [norm_mul, norm_one] at n
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  nlinarith [norm_nonneg a, norm_nonneg z]

omit hζ in
theorem split_product {w R a γ γ' r k : ℂ} (n : w + R ≠ 0) (sp : a * (w + R) = -(r * Complex.I)) (sq : R ^ 2 = w ^ 2 + r ^ 2) (c1 : γ * γ' = 1) (c2 : γ + γ' = 2 * k) :
    w + r * k * Complex.I = (w + R) / 2 * ((1 - a * γ) * (1 - a * γ')) := by
  have x : (w + R) * ((1 - a * γ) * (1 - a * γ')) = (w + R) + r * Complex.I * (γ + γ') + a * -(r * Complex.I) * (γ * γ') := by linear_combination (-(γ + γ') + a * (γ * γ')) * sp
  have y : a * -(r * Complex.I) = w - R := by
    refine mul_right_cancel₀ n ?_
    calc _ = a * (w + R) * -(r * Complex.I) := by ring
      _ = r ^ 2 * (Complex.I * Complex.I) := by rw [sp]; ring
      _ = _ := by rw [Complex.I_mul_I]; linear_combination sq
  rw [c1, c2, y] at x
  linear_combination -x / 2

omit hζ in
theorem split_middle {w R a r : ℂ} (n : w + R ≠ 0) (sp : a * (w + R) = -(r * Complex.I)) (sq : R ^ 2 = w ^ 2 + r ^ 2) : (w + R) / 2 * (1 - a ^ 2) = R := by
  have y : (w + R) * ((w + R) * a ^ 2) = -r ^ 2 := by
    calc _ = (a * (w + R)) ^ 2 := by ring
      _ = r ^ 2 * (Complex.I * Complex.I) := by rw [sp]; ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  refine mul_left_cancel₀ n ?_
  linear_combination -y / 2 - sq / 2

omit hζ in
theorem split_sum {a γ γ' : ℂ} (n1 : 1 - a * γ ≠ 0) (n2 : 1 - a * γ' ≠ 0) (c1 : γ * γ' = 1) : (1 - a * γ)⁻¹ + (1 - a * γ')⁻¹ - 1 = (1 - a ^ 2) * ((1 - a * γ) * (1 - a * γ'))⁻¹ := by
  field_simp
  linear_combination -a ^ 2 * c1

/-- **The source splits.** On the circle around the event, one over the complex time is the sum of an analytic function of the point on the circle and of an analytic function of the conjugate of the point. -/
theorem parts (θ : ℝ) : (ζ + ((τ + ρ * Real.cos θ : ℝ) : ℂ) * Complex.I)⁻¹ = (root ζ ρ τ)⁻¹ * ((1 - spot ζ ρ τ * rim θ)⁻¹ + (1 - spot ζ ρ τ * conj (rim θ))⁻¹ - 1) := by
  have n1 : 1 - spot ζ ρ τ * rim θ ≠ 0 := away (rim_mem θ) (spot_small hζ ρ τ)
  have n2 : 1 - spot ζ ρ τ * conj (rim θ) ≠ 0 := by
    refine away ?_ (spot_small hζ ρ τ)
    have := rim_mem θ
    rw [mem_closedBall_zero_iff] at this ⊢
    rwa [RCLike.norm_conj]
  have n4 := sum_ne hζ ρ τ
  have sp : spot ζ ρ τ * (ζ + τ * Complex.I + root ζ ρ τ) = -(ρ * Complex.I) := div_mul_cancel₀ _ n4
  have e := split_product n4 sp (root_sq ρ τ) (rim_conj θ) (rim_cos θ)
  have z := split_middle n4 sp (root_sq ρ τ)
  have e' : ζ + ((τ + ρ * Real.cos θ : ℝ) : ℂ) * Complex.I = ζ + τ * Complex.I + ρ * (Real.cos θ : ℂ) * Complex.I := by
    push_cast
    ring
  have n6 : (1 - spot ζ ρ τ ^ 2) ≠ 0 := fun h => by
    rw [h, mul_zero] at z
    exact root_ne hζ ρ τ z.symm
  rw [split_sum n1 n2 (rim_conj θ), e', e]
  nth_rw 2 [← z]
  rw [mul_inv, mul_inv, mul_inv, mul_assoc, inv_mul_cancel_left₀ n6]

omit hζ in
/-- The analytic function that belongs to one source. It vanishes in the middle. -/
noncomputable def ripple (ζ : ℂ) (ρ τ : ℝ) (z : ℂ) : ℂ := (root ζ ρ τ)⁻¹ * ((1 - spot ζ ρ τ * z)⁻¹ - 1) + conj (root ζ ρ τ)⁻¹ * ((1 - conj (spot ζ ρ τ) * z)⁻¹ - 1)

omit hζ in
theorem ripple_zero : ripple ζ ρ τ 0 = 0 := by simp [ripple]

omit hζ in
theorem good_inv {a : ℂ} (ha : ‖a‖ < 1) : Good fun z => (1 - a * z)⁻¹ := by
  refine DiffContOnCl.inv ?_ fun z hz => ?_
  · exact ((differentiable_const _).sub ((differentiable_const _).mul differentiable_id)).diffContOnCl
  · rw [closure_ball _ one_ne_zero] at hz
    exact away hz ha

theorem ripple_good : Good (ripple ζ ρ τ) := by
  have s := spot_small hζ ρ τ
  have s' : ‖conj (spot ζ ρ τ)‖ < 1 := by rwa [RCLike.norm_conj]
  exact ((Good.const _).mul ((good_inv s).sub_const 1)).add ((Good.const _).mul ((good_inv s').sub_const 1))

/-- The logarithm of the metric on the axis is its value at the event and the real part of an analytic function. -/
theorem ripple_re (θ : ℝ) : ((ζ + ((τ + ρ * Real.cos θ : ℝ) : ℂ) * Complex.I)⁻¹).re = ((root ζ ρ τ)⁻¹).re + (ripple ζ ρ τ (rim θ)).re := by
  rw [parts hζ ρ τ θ, ripple, Complex.add_re]
  have c : (conj (root ζ ρ τ)⁻¹ * ((1 - conj (spot ζ ρ τ) * rim θ)⁻¹ - 1)).re = ((root ζ ρ τ)⁻¹ * ((1 - spot ζ ρ τ * conj (rim θ))⁻¹ - 1)).re := by
    rw [← Complex.conj_re]
    simp
  rw [c, ← Complex.add_re, ← Complex.add_re]
  congr 1
  ring

omit hζ in
/-- The analytic function that belongs to all the waves together. -/
noncomputable def swell (L : List (ℂ × ℝ)) (ρ τ : ℝ) (z : ℂ) : ℂ := (L.map fun p => 2 * p.2 * ripple p.1 ρ τ z).sum

omit hζ in
theorem swell_zero (L : List (ℂ × ℝ)) : swell L ρ τ 0 = 0 := by
  rw [swell]
  simp only [ripple_zero, mul_zero]
  simp

omit hζ in
theorem swell_good {L : List (ℂ × ℝ)} (hL : ∀ p ∈ L, 0 < p.1.re) : Good (swell L ρ τ) := by
  induction L with
  | nil => exact Good.const 0
  | cons p L ih =>
    have a := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have b := (Good.const (2 * p.2)).mul (ripple_good (hL p List.mem_cons_self) ρ τ)
    have e : swell (p :: L) ρ τ = fun z => 2 * p.2 * ripple p.1 ρ τ z + swell L ρ τ z := funext fun z => by rw [swell, List.map_cons, List.sum_cons, swell]
    rw [e]
    exact b.add a

omit hζ in
/-- **From the axis to the event.** -/
theorem rise_around {L : List (ℂ × ℝ)} (hL : ∀ p ∈ L, 0 < p.1.re) (θ : ℝ) : rise L (τ + ρ * Real.cos θ) = height L ρ τ + (swell L ρ τ (rim θ)).re := by
  induction L with
  | nil => simp [rise, height, swell]
  | cons p L ih =>
    have a := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have b := ripple_re (hL p List.mem_cons_self) ρ τ θ
    simp only [rise, height, swell, List.map_cons, List.sum_cons] at a ⊢
    rw [a, b, Complex.add_re, show (2 * (p.2 : ℂ) * ripple p.1 ρ τ (rim θ)) = ((2 * p.2 : ℝ) : ℂ) * ripple p.1 ρ τ (rim θ) by push_cast; ring, Complex.re_ofReal_mul]
    ring

omit hζ in
/-- **On the axis the formula gives the metric of the axis.** -/
theorem height_axis {L : List (ℂ × ℝ)} (hL : ∀ p ∈ L, 0 < p.1.re) : height L 0 τ = rise L τ := by
  rw [height, rise]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [root_axis (hL p hp) τ]

omit hζ in
/-- The metric at the event: the two lengths are `e^H` and `e^{-H}`. -/
noncomputable def place (L : List (ℂ × ℝ)) (ρ τ : ℝ) (a b : Bool) : ℂ := if a = b then ((if a then Real.exp (-height L ρ τ) else Real.exp (height L ρ τ) : ℝ) : ℂ) else 0

omit hζ in
/-- The analytic matrix that leads from the event to the axis. The sign `s` turns it into its inverse. -/
noncomputable def lead (L : List (ℂ × ℝ)) (ρ τ : ℝ) (s : ℂ) (z : ℂ) (a b : Bool) : ℂ := if a = b then Complex.exp ((if a then -s else s) * swell L ρ τ z / 2) else 0

omit hζ in
theorem exp_square (x : ℂ) : conj (Complex.exp (x / 2)) * Complex.exp (x / 2) = (Real.exp x.re : ℂ) := by
  rw [← Complex.exp_conj, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  have h := Complex.add_conj x
  rw [map_div₀, show conj (2 : ℂ) = 2 from Complex.conj_ofNat 2]
  push_cast at h ⊢
  linear_combination h / 2

omit hζ in
theorem lead_good {L : List (ℂ × ℝ)} (hL : ∀ p ∈ L, 0 < p.1.re) (s : ℂ) (a b : Bool) : Good fun z => lead L ρ τ s z a b := by
  by_cases h : a = b
  · have g := ((Good.const ((if a then -s else s) / 2)).mul (swell_good ρ τ hL)).exp
    have e : (fun z => lead L ρ τ s z a b) = fun z => Complex.exp ((if a then -s else s) / 2 * swell L ρ τ z) := funext fun z => by
      rw [lead, if_pos h]
      ring_nf
    rw [e]
    exact g
  · simp only [lead, h, if_false]
    exact Good.const 0

omit hζ in
theorem lead_start (L : List (ℂ × ℝ)) (s : ℂ) (u : Bool → ℂ) : (fun a => ∑ b, lead L ρ τ s 0 a b * u b) = u := by
  funext a
  cases a <;> simp [lead, swell_zero]

omit hζ in
/-- **The metric on the axis splits around every event.** -/
theorem pulse_split {L : List (ℂ × ℝ)} (hL : ∀ p ∈ L, 0 < p.1.re) : Split (fun θ a b => shaped (tones L) a b (τ + ρ * Real.cos θ)) (place L ρ τ) (lead L ρ τ 1) (lead L ρ τ (-1)) where
  splits θ a b := by
    rw [shaped_tones, rise_around ρ τ hL θ]
    have p := exp_square (swell L ρ τ (rim θ))
    have m := exp_square (-swell L ρ τ (rim θ))
    rw [Complex.neg_re] at m
    cases a <;> cases b <;> simp [place, lead, -Complex.ofReal_exp]
    · rw [Real.exp_add, Complex.ofReal_mul, ← p]
      ring
    · rw [Real.exp_add, Complex.ofReal_mul, ← m]
      ring
  good := lead_good ρ τ hL 1
  back := lead_good ρ τ hL (-1)
  start := lead_start ρ τ L 1
  start' := lead_start ρ τ L (-1)
  inverse θ u := by
    funext a
    cases a <;> simp [lead, ← mul_assoc, ← Complex.exp_add] <;> ring_nf <;> simp

omit hζ in
theorem form_place (L : List (ℂ × ℝ)) (v : Bool → ℂ) : form (place L ρ τ) v = ((‖v false‖ ^ 2 * Real.exp (height L ρ τ) + ‖v true‖ ^ 2 * Real.exp (-height L ρ τ) : ℝ) : ℂ) := by
  have n : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [form, place, Fintype.sum_bool]
  simp only [if_true, if_false, Bool.true_eq_false, Bool.false_eq_true, mul_zero, zero_mul, add_zero, zero_add]
  rw [show ∀ x y z : ℂ, x * y * z = x * z * y from fun x y z => by ring, n, show ∀ x y z : ℂ, conj x * y * z = conj x * z * y from fun x y z => by ring, n]
  push_cast
  ring

omit hζ in
/-- **The geometry at an event is a least value.** Each trial gives the average of the metric on the axis over the instants `τ + ρ cos θ`. The least of these averages is `|v₁|² e^H + |v₂|² e^{-H}`, where `H` is the height at the event. -/
theorem least_height {L : List (ℂ × ℝ)} (hL : ∀ p ∈ L, 0 < p.1.re) (v : Bool → ℂ) :
    IsLeast {s : ℝ | ∃ p, Trial p v ∧ s = (∫ θ, form (fun a b => shaped (tones L) a b (τ + ρ * Real.cos θ)) (p (rim θ)) ∂around).re} (‖v false‖ ^ 2 * Real.exp (height L ρ τ) + ‖v true‖ ^ 2 * Real.exp (-height L ρ τ)) := by
  have l := least (pulse_split ρ τ hL) (fun u => by rw [form_place, Complex.ofReal_re]; positivity) v
  rwa [form_place, Complex.ofReal_re] at l

omit hζ in
/-- The derivative of a square root that is known to be continuous. -/
theorem square_root {f g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (h : ∀ y, f y ^ 2 = g y) (c : ContinuousAt f x) (n : f x ≠ 0) (d : HasDerivAt g g' x) : HasDerivAt f (g' / (2 * f x)) x := by
  rw [hasDerivAt_iff_tendsto_slope] at d ⊢
  have two : f x + f x ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero n
  have s : Tendsto (fun y => f y + f x) (𝓝[≠] x) (𝓝 (f x + f x)) := (c.add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  have q := d.div s two
  rw [← two_mul] at q
  refine q.congr' ?_
  filter_upwards [s.eventually_ne two] with y hy
  simp only [slope, vsub_eq_sub, Pi.div_apply]
  rw [← h, ← h, div_eq_iff hy, smul_mul_assoc]
  congr 1
  ring

theorem root_time : HasDerivAt (fun τ : ℝ => root ζ ρ τ) ((ζ + τ * Complex.I) * Complex.I / root ζ ρ τ) τ := by
  have a : HasDerivAt (fun τ : ℝ => ζ + (τ : ℂ) * Complex.I) Complex.I τ := by simpa using ((hasDerivAt_id (τ : ℂ)).comp_ofReal.mul_const Complex.I).const_add ζ
  have d : HasDerivAt (fun τ : ℝ => (ζ + τ * Complex.I) ^ 2 + (ρ : ℂ) ^ 2) (2 * (ζ + τ * Complex.I) * Complex.I) τ := by simpa using (a.pow 2).add_const ((ρ : ℂ) ^ 2)
  have c : ContinuousAt (fun τ : ℝ => root ζ ρ τ) τ := by
    have k : Continuous fun τ : ℝ => reach ζ ρ τ := by unfold reach; fun_prop
    exact ContinuousAt.comp (g := fun z : ℂ => z ^ (2⁻¹ : ℂ)) (f := fun τ : ℝ => reach ζ ρ τ) (continuousAt_cpow_const (reach_slit hζ ρ τ)) k.continuousAt
  refine (square_root (fun τ => root_sq ρ τ) c (root_ne hζ ρ τ) d).congr_deriv ?_
  rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]

theorem root_space : HasDerivAt (fun ρ : ℝ => root ζ ρ τ) (ρ / root ζ ρ τ) ρ := by
  have d : HasDerivAt (fun ρ : ℝ => (ζ + τ * Complex.I) ^ 2 + (ρ : ℂ) ^ 2) (2 * ρ) ρ := by simpa using (((hasDerivAt_id (ρ : ℂ)).comp_ofReal).pow 2).const_add ((ζ + τ * Complex.I) ^ 2)
  have c : ContinuousAt (fun ρ : ℝ => root ζ ρ τ) ρ := by
    have k : Continuous fun ρ : ℝ => reach ζ ρ τ := by unfold reach; fun_prop
    exact ContinuousAt.comp (g := fun z : ℂ => z ^ (2⁻¹ : ℂ)) (f := fun ρ : ℝ => reach ζ ρ τ) (continuousAt_cpow_const (reach_slit hζ ρ τ)) k.continuousAt
  refine (square_root (fun ρ => root_sq ρ τ) c (root_ne hζ ρ τ) d).congr_deriv ?_
  rw [mul_div_mul_left _ _ two_ne_zero]

omit hζ in
theorem inv_power {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) (r : f x ≠ 0) (n : ℕ) : HasDerivAt (fun y => (f y)⁻¹ ^ n) (-n * f' * (f x)⁻¹ ^ (n + 1)) x := by
  have i : HasDerivAt (fun y => (f y)⁻¹) (-f' / f x ^ 2) x := by simpa using (hasDerivAt_const x (1 : ℂ)).fun_div h r
  refine (i.pow n).congr_deriv ?_
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, div_eq_mul_inv, ← inv_pow]
    push_cast
    ring

theorem inv_time (n : ℕ) : HasDerivAt (fun τ : ℝ => (root ζ ρ τ)⁻¹ ^ n) (-n * ((ζ + τ * Complex.I) * Complex.I) * (root ζ ρ τ)⁻¹ ^ (n + 2)) τ := by
  refine (inv_power (root_time hζ ρ τ) (root_ne hζ ρ τ) n).congr_deriv ?_
  ring

theorem inv_space (n : ℕ) : HasDerivAt (fun ρ : ℝ => (root ζ ρ τ)⁻¹ ^ n) (-n * ρ * (root ζ ρ τ)⁻¹ ^ (n + 2)) ρ := by
  refine (inv_power (root_space hζ ρ τ) (root_ne hζ ρ τ) n).congr_deriv ?_
  ring

omit hζ in
theorem real_part {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) : HasDerivAt (fun x => (f x).re) f'.re x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

theorem time_twice : HasDerivAt (fun τ : ℝ => -((ζ + τ * Complex.I) * Complex.I) * (root ζ ρ τ)⁻¹ ^ 3) ((root ζ ρ τ)⁻¹ ^ 3 - 3 * (ζ + τ * Complex.I) ^ 2 * (root ζ ρ τ)⁻¹ ^ 5) τ := by
  have a : HasDerivAt (fun τ : ℝ => -((ζ + (τ : ℂ) * Complex.I) * Complex.I)) (-(Complex.I * Complex.I)) τ := by simpa using ((((hasDerivAt_id (τ : ℂ)).comp_ofReal.mul_const Complex.I).const_add ζ).mul_const Complex.I).neg
  refine (a.mul (inv_time hζ ρ τ 3)).congr_deriv ?_
  have i := Complex.I_mul_I
  push_cast
  linear_combination (-(root ζ ρ τ)⁻¹ ^ 3 + 3 * (ζ + τ * Complex.I) ^ 2 * (root ζ ρ τ)⁻¹ ^ 5) * i

theorem space_twice : HasDerivAt (fun ρ : ℝ => -(ρ : ℂ) * (root ζ ρ τ)⁻¹ ^ 3) (-(root ζ ρ τ)⁻¹ ^ 3 + 3 * (ρ : ℂ) ^ 2 * (root ζ ρ τ)⁻¹ ^ 5) ρ := by
  have a : HasDerivAt (fun ρ : ℝ => -(ρ : ℂ)) (-1) ρ := by simpa using ((hasDerivAt_id (ρ : ℂ)).comp_ofReal).neg
  refine (a.mul (inv_space hζ ρ τ 3)).congr_deriv ?_
  push_cast
  ring

omit hζ in
/-- **The height is a cylinder wave.** It has first and second derivatives in the time and in the distance, and away from the axis it obeys `H_ττ = H_ρρ + H_ρ/ρ`. -/
theorem height_waves {L : List (ℂ × ℝ)} (hL : ∀ p ∈ L, 0 < p.1.re) : ∃ Hτ Hττ Hρ Hρρ : ℝ → ℝ → ℝ, ∀ ρ τ,
    HasDerivAt (fun τ => height L ρ τ) (Hτ ρ τ) τ ∧ HasDerivAt (fun τ => Hτ ρ τ) (Hττ ρ τ) τ ∧ HasDerivAt (fun ρ => height L ρ τ) (Hρ ρ τ) ρ ∧ HasDerivAt (fun ρ => Hρ ρ τ) (Hρρ ρ τ) ρ ∧ (ρ ≠ 0 → Hττ ρ τ = Hρρ ρ τ + Hρ ρ τ / ρ) := by
  induction L with
  | nil => exact ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun ρ τ => ⟨by simpa [height] using hasDerivAt_const τ (0 : ℝ), hasDerivAt_const _ _, by simpa [height] using hasDerivAt_const ρ (0 : ℝ), hasDerivAt_const _ _, by simp⟩⟩
  | cons p L ih =>
    obtain ⟨A, B, C, D, h⟩ := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have hp := hL p List.mem_cons_self
    refine ⟨fun ρ τ => 2 * p.2 * (-((p.1 + τ * Complex.I) * Complex.I) * (root p.1 ρ τ)⁻¹ ^ 3).re + A ρ τ, fun ρ τ => 2 * p.2 * ((root p.1 ρ τ)⁻¹ ^ 3 - 3 * (p.1 + τ * Complex.I) ^ 2 * (root p.1 ρ τ)⁻¹ ^ 5).re + B ρ τ, fun ρ τ => 2 * p.2 * (-(ρ : ℂ) * (root p.1 ρ τ)⁻¹ ^ 3).re + C ρ τ, fun ρ τ => 2 * p.2 * (-(root p.1 ρ τ)⁻¹ ^ 3 + 3 * (ρ : ℂ) ^ 2 * (root p.1 ρ τ)⁻¹ ^ 5).re + D ρ τ, fun ρ τ => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := h ρ τ
    have e : ∀ ρ τ, height (p :: L) ρ τ = 2 * p.2 * ((root p.1 ρ τ)⁻¹).re + height L ρ τ := fun ρ τ => by rw [height, List.map_cons, List.sum_cons, height]
    have t1 := real_part (inv_time hp ρ τ 1)
    have s1 := real_part (inv_space hp ρ τ 1)
    simp only [pow_one, Nat.cast_one, neg_mul, one_mul] at t1 s1
    simp only [e, neg_mul]
    refine ⟨(t1.const_mul _).add h1, ?_, (s1.const_mul _).add h3, ?_, fun r0 => ?_⟩
    · have := real_part (time_twice hp ρ τ)
      simp only [neg_mul] at this
      exact (this.const_mul _).add h2
    · have := real_part (space_twice hp ρ τ)
      simp only [neg_mul] at this
      exact (this.const_mul _).add h4
    · rw [h5 r0]
      have r := root_ne hp ρ τ
      have sq := root_sq (ζ := p.1) ρ τ
      have k : ((ρ : ℂ) * (root p.1 ρ τ)⁻¹ ^ 3).re = ρ * ((root p.1 ρ τ)⁻¹ ^ 3).re := Complex.re_ofReal_mul _ _
      have q : (root p.1 ρ τ)⁻¹ ^ 3 - 3 * (p.1 + τ * Complex.I) ^ 2 * (root p.1 ρ τ)⁻¹ ^ 5 = (-(root p.1 ρ τ)⁻¹ ^ 3 + 3 * (ρ : ℂ) ^ 2 * (root p.1 ρ τ)⁻¹ ^ 5) - (root p.1 ρ τ)⁻¹ ^ 3 := by
        have w : (p.1 + τ * Complex.I) ^ 2 = root p.1 ρ τ ^ 2 - (ρ : ℂ) ^ 2 := by rw [sq]; ring
        rw [w]
        field_simp
        ring
      rw [q, Complex.sub_re, Complex.neg_re, k]
      field_simp
      ring

#print axioms tilt_re
#print axioms reach_slit
#print axioms root_sq
#print axioms root_re
#print axioms sum_ne
#print axioms root_ne
#print axioms root_axis
#print axioms spot_small
#print axioms away
#print axioms split_product
#print axioms split_middle
#print axioms split_sum
#print axioms parts
#print axioms ripple_zero
#print axioms good_inv
#print axioms ripple_good
#print axioms ripple_re
#print axioms swell_zero
#print axioms swell_good
#print axioms rise_around
#print axioms height_axis
#print axioms exp_square
#print axioms lead_good
#print axioms lead_start
#print axioms pulse_split
#print axioms form_place
#print axioms least_height
#print axioms square_root
#print axioms root_time
#print axioms root_space
#print axioms inv_power
#print axioms inv_time
#print axioms inv_space
#print axioms real_part
#print axioms time_twice
#print axioms space_twice
#print axioms height_waves
end Pulses
