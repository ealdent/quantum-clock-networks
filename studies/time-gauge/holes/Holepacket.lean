import Insidehole
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/- **There are fading solutions of the equation without time for the inside of a black hole.**

`Insidehole` shows what follows for every solution of `∂_b ∂_c Ψ = κ (κ - h b) Ψ` that fades for large positive and negative `c`. This page shows that there are such solutions.

With `α = 1 - i c` and `β = 1 + i B` the function `packet B c = β ^ (-1/2) * exp (-2 √α √β)` satisfies `∂_B ∂_c packet = packet` (`packet_along`, `slope_inward`). It falls faster than `1 / (1 + c ^ 2)`, evenly for all `B` in a bounded set (`packet_small`).

Let the content have finitely many fixed levels `w j` with the energies `e j b`, which may depend on the size `b` of the sphere. Put `B_j b = ∫ κ (κ - e j)` from a fixed size `a` to `b`. Then `∑ j, packet (B_j b) c • w j` solves the equation and fades, for `b` in any bounded open interval (`there_are`).

Its part with the momentum `k ≠ 0` is `share k • ∑ j, turn (- B_j b / k) • w j` (`state_part`). The number `share k` is zero for `k < 0` and not zero for `0 < k` (`share_ne_iff`). So if the levels are independent, every part with a positive momentum is there, at every size (`not_empty`). For positive `κ` this includes `k = κ`. If two levels have different energies at the size `b`, the state of the content is another one at every other size near `b`, and not only another factor (`changes`). `two_levels` is an example with all these properties.

For this, two general facts are proved by elementary means. A continuous and bounded function with a finite sum and without any momentum other than zero is zero (`nothing`). Therefore a fading state that is not zero has a part with some `k ≠ 0` that is not zero (`some_part`).

What this does not show. The levels are fixed. Contents whose energies at different sizes do not commute are not treated, and neither are infinitely many levels. In these solutions the levels do not pass into each other: each level only turns, and the change is in the phases between them. The energies must be continuous for all real `b`. An energy such as `κ q ^ 2 / b ^ 2` must therefore be changed near `b = 0`, outside the interval. The solutions contain only positive momenta. Nothing is said about which fading solution is the right one for a real black hole. -/
namespace Holepacket
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Filter Topology Set OneTime Insidehole ContinuousLinearMap

/-- The principal square root of `1 + i x`. -/
noncomputable def root (x : ℝ) : ℂ := (1 + Complex.I * x) ^ (1 / 2 : ℂ)

/-- The square of the root is `1 + i x`. -/
theorem root_sq (x : ℝ) : root x ^ 2 = 1 + Complex.I * x := by
  rw [root, ← Complex.cpow_nat_mul]
  norm_num

/-- The real part of the root is positive. -/
theorem root_re_pos (x : ℝ) : 0 < (root x).re := by
  have n : (1 + Complex.I * x : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  rw [root, Complex.cpow_def_of_ne_zero n, Complex.exp_re]
  have e : (Complex.log (1 + Complex.I * x) * (1 / 2)).im = (1 + Complex.I * x : ℂ).arg / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.im_mul_ofReal, Complex.log_im]
    ring
  rw [e]
  have a := Complex.neg_pi_lt_arg (1 + Complex.I * x)
  have b : (1 + Complex.I * x : ℂ).arg < Real.pi := by
    refine lt_of_le_of_ne (Complex.arg_le_pi _) fun h => ?_
    have := (Complex.arg_eq_pi_iff.mp h).1
    norm_num at this
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

/-- The root is not zero. -/
theorem root_ne (x : ℝ) : root x ≠ 0 := fun h => by simpa [h] using root_re_pos x

/-- The two sides of `root x ^ 2 = 1 + i x`. -/
theorem root_parts (x : ℝ) : (root x).re ^ 2 - (root x).im ^ 2 = 1 ∧ 2 * ((root x).re * (root x).im) = x := by
  have r := congrArg Complex.re (root_sq x)
  have i := congrArg Complex.im (root_sq x)
  simp [pow_two] at r i
  exact ⟨by nlinarith, by nlinarith⟩

/-- The size of the root, from its two parts. -/
theorem root_norm_sq (x : ℝ) : ‖root x‖ ^ 2 = (root x).re ^ 2 + (root x).im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- The size of the root is at least one. -/
theorem one_le_root (x : ℝ) : 1 ≤ ‖root x‖ := by
  have := root_norm_sq x
  have := (root_parts x).1
  nlinarith [norm_nonneg (root x), sq_nonneg (root x).im]

/-- The square of the size of the root is at most `1 + x ^ 2`. -/
theorem root_norm_le (x : ℝ) : ‖root x‖ ^ 2 ≤ 1 + x ^ 2 := by
  have a := root_norm_sq x
  obtain ⟨b, c⟩ := root_parts x
  have e : x ^ 2 = (2 * ((root x).re * (root x).im)) ^ 2 := by rw [c]
  have d : (‖root x‖ ^ 2) ^ 2 = 1 + x ^ 2 := by
    rw [a, e]
    linear_combination ((root x).re ^ 2 - (root x).im ^ 2 + 1) * b
  nlinarith [one_le_root x]

/-- The slope of the root. -/
theorem root_moves (x : ℝ) : HasDerivAt root (Complex.I * (2 * root x)⁻¹) x := by
  have s : (1 + Complex.I * x : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
  have d : HasDerivAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) (2 * root x)⁻¹ (1 + Complex.I * x) := by
    refine HasDerivAt.of_local_left_inverse (f := fun z => z ^ 2) (continuousAt_cpow_const s) ?_ (mul_ne_zero two_ne_zero (root_ne x)) (Eventually.of_forall fun z => ?_)
    · change HasDerivAt (fun z : ℂ => z ^ 2) (2 * root x) (root x)
      simpa using hasDerivAt_pow 2 (root x)
    · change (z ^ (1 / 2 : ℂ)) ^ 2 = z
      rw [← Complex.cpow_nat_mul]
      norm_num
  have l : HasDerivAt (fun x : ℝ => (1 + Complex.I * x : ℂ)) Complex.I x := by
    simpa using ((hasDerivAt_id x).ofReal_comp.const_mul Complex.I).const_add 1
  exact d.scomp x l

/-- The root is continuous. -/
theorem root_cont : Continuous root := continuous_iff_continuousAt.mpr fun x => (root_moves x).continuousAt

/-- The factor that fades. -/
noncomputable def fall (B c : ℝ) : ℂ := Complex.exp (-2 * (root (-c) * root B))

/-- **A solution that fades.** With `α = 1 - i c` and `β = 1 + i B` it is `β ^ (-1/2) * exp (-2 √α √β)`. -/
noncomputable def packet (B c : ℝ) : ℂ := (root B)⁻¹ * fall B c

/-- The slope of `packet` in `c`. -/
noncomputable def slope (B c : ℝ) : ℂ := Complex.I * (root (-c))⁻¹ * fall B c

/-- The factor that fades is continuous in both numbers. -/
theorem fall_cont : Continuous fun p : ℝ × ℝ => fall p.1 p.2 := by
  unfold fall
  have a := root_cont.comp (continuous_snd (X := ℝ) (Y := ℝ)).neg
  have b := root_cont.comp (continuous_fst (X := ℝ) (Y := ℝ))
  exact Complex.continuous_exp.comp (continuous_const.mul (a.mul b))

/-- The fading solution is continuous in both numbers. -/
theorem packet_cont : Continuous fun p : ℝ × ℝ => packet p.1 p.2 :=
  ((root_cont.comp continuous_fst).inv₀ fun p => root_ne p.1).mul fall_cont

/-- Its slope in `c` is continuous in both numbers. -/
theorem slope_cont : Continuous fun p : ℝ × ℝ => slope p.1 p.2 :=
  (continuous_const.mul ((root_cont.comp continuous_snd.neg).inv₀ fun p => root_ne (-p.2))).mul fall_cont

/-- The fading solution is nowhere zero. -/
theorem packet_ne (B c : ℝ) : packet B c ≠ 0 := mul_ne_zero (inv_ne_zero (root_ne B)) (Complex.exp_ne_zero _)

/-- The slope of the root of `1 - i c`. -/
theorem root_back (c : ℝ) : HasDerivAt (fun c => root (-c)) (-(Complex.I * (2 * root (-c))⁻¹)) c := by
  simpa [Function.comp_def] using (root_moves (-c)).scomp c (hasDerivAt_neg c)

/-- The slope of the fading factor in `c`. -/
theorem fall_along (B c : ℝ) : HasDerivAt (fall B) (Complex.I * (root (-c))⁻¹ * root B * fall B c) c := by
  refine (((root_back c).mul_const (root B)).const_mul (-2)).cexp.congr_deriv ?_
  have := root_ne (-c)
  rw [fall]
  field_simp

/-- The slope of the fading solution in `c`. -/
theorem packet_along (B c : ℝ) : HasDerivAt (packet B) (slope B c) c := by
  refine ((fall_along B c).const_mul (root B)⁻¹).congr_deriv ?_
  have := root_ne B
  rw [slope]
  field_simp

/-- The two slopes of `packet`, one after the other, give `packet` again. -/
theorem slope_inward (B c : ℝ) : HasDerivAt (fun B => slope B c) (packet B c) B := by
  have f : HasDerivAt (fun B => fall B c) (fall B c * (-2 * (root (-c) * (Complex.I * (2 * root B)⁻¹)))) B := (((root_moves B).const_mul (root (-c))).const_mul (-2)).cexp
  refine (f.const_mul (Complex.I * (root (-c))⁻¹)).congr_deriv ?_
  have h1 := root_ne B
  have h2 := root_ne (-c)
  rw [packet]
  field_simp
  linear_combination (-(fall B c)) * Complex.I_sq

/-- One divided by the root has at most the size one. -/
theorem inv_root_le (x : ℝ) : ‖(root x)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (one_le_root x)

/-- The bound for the values of `B`. -/
noncomputable def size (B : ℝ) : ℝ := 645120 * (1 + B ^ 2) ^ 2

/-- The bound is not negative. -/
theorem size_nonneg (B : ℝ) : 0 ≤ size B := by unfold size; positivity

/-- The real part of the product of the two roots stays large when `c` is large and `B` is bounded. -/
theorem root_product (B c : ℝ) : (root (-c)).re / (root B).re ≤ 2 * (root (-c) * root B).re := by
  have x0 := root_re_pos (-c)
  have u0 := root_re_pos B
  have p := (root_parts (-c)).1
  have q := (root_parts B).1
  rw [Complex.mul_re, div_le_iff₀ u0]
  generalize (root (-c)).re = x at *
  generalize (root (-c)).im = y at *
  generalize (root B).re = u at *
  generalize (root B).im = v at *
  have u1 : 1 ≤ u ^ 2 := by nlinarith [sq_nonneg v]
  have k : (2 * u * (y * v)) ^ 2 ≤ (x * (2 * u ^ 2 - 1)) ^ 2 := by
    have e1 : y ^ 2 = x ^ 2 - 1 := by linarith
    have e2 : v ^ 2 = u ^ 2 - 1 := by linarith
    have : (x * (2 * u ^ 2 - 1)) ^ 2 - (2 * u * (y * v)) ^ 2 = x ^ 2 + 4 * u ^ 2 * (u ^ 2 - 1) := by
      rw [show (2 * u * (y * v)) ^ 2 = 4 * u ^ 2 * (y ^ 2 * v ^ 2) by ring, e1, e2]
      ring
    nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr u1), sq_nonneg x]
  have := abs_le_of_sq_le_sq k (mul_nonneg x0.le (by linarith))
  have := le_of_abs_le this
  nlinarith

/-- **The fall is fast, and evenly so for all `B` in a bounded set.** -/
theorem fall_small (B c : ℝ) : ‖fall B c‖ ≤ size B * ((1 + c ^ 2)⁻¹) ^ 2 := by
  have x0 := root_re_pos (-c)
  have u0 := root_re_pos B
  have h := root_product B c
  have n : ‖fall B c‖ = Real.exp (-(2 * (root (-c) * root B).re)) := by
    rw [fall, Complex.norm_exp]
    congr 1
    rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    ring
  have t0 : 0 < (root (-c)).re / (root B).re := div_pos x0 u0
  have x8 : (1 + c ^ 2) ^ 2 ≤ 16 * (root (-c)).re ^ 8 := by
    obtain ⟨p, q⟩ := root_parts (-c)
    have : 1 + c ^ 2 ≤ 4 * (root (-c)).re ^ 4 := by
      have : c ^ 2 = 4 * ((root (-c)).re ^ 2 * (root (-c)).im ^ 2) := by
        have q2 : (2 * ((root (-c)).re * (root (-c)).im)) ^ 2 = (-c) ^ 2 := congrArg (· ^ 2) q
        linarith
      rw [this, show (root (-c)).im ^ 2 = (root (-c)).re ^ 2 - 1 by linarith]
      nlinarith [sq_nonneg (root (-c)).im]
    calc (1 + c ^ 2) ^ 2 ≤ (4 * (root (-c)).re ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      _ = _ := by ring
  have u8 : (root B).re ^ 8 ≤ (1 + B ^ 2) ^ 2 := by
    obtain ⟨p, q⟩ := root_parts B
    have : (root B).re ^ 4 ≤ 1 + B ^ 2 := by
      have : B ^ 2 = 4 * ((root B).re ^ 2 * (root B).im ^ 2) := by
        conv_lhs => rw [← q]
        ring
      rw [this, show (root B).im ^ 2 = (root B).re ^ 2 - 1 by linarith]
      have : 1 ≤ (root B).re ^ 2 := by nlinarith [sq_nonneg (root B).im]
      nlinarith
    calc (root B).re ^ 8 = ((root B).re ^ 4) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) this 2
  have e := Real.pow_div_factorial_le_exp _ t0.le 8
  rw [n, Real.exp_neg]
  have e2 : ((root (-c)).re / (root B).re) ^ 8 / (Nat.factorial 8 : ℕ) ≤ Real.exp (2 * (root (-c) * root B).re) := e.trans (Real.exp_le_exp.mpr h)
  have f8 : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [f8, div_pow] at e2
  have pos : 0 < (root (-c)).re ^ 8 / (root B).re ^ 8 / 40320 := by positivity
  refine (inv_anti₀ pos e2).trans ?_
  rw [size, inv_div, inv_pow, ← div_eq_mul_inv, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul u8 x8 (by positivity) (by positivity)
  nlinarith

/-- The bound `1 / (1 + c ^ 2)` is at most one. -/
theorem share_le (c : ℝ) : (1 + c ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg c])

/-- The bound `1 / (1 + c ^ 2)` is positive. -/
theorem share_pos (c : ℝ) : 0 < (1 + c ^ 2)⁻¹ := by positivity

/-- A weaker bound for the fading factor, which is enough for most steps. -/
theorem fall_less (B c : ℝ) : ‖fall B c‖ ≤ size B * (1 + c ^ 2)⁻¹ := by
  refine (fall_small B c).trans (mul_le_mul_of_nonneg_left ?_ (size_nonneg B))
  nlinarith [share_le c, share_pos c]

/-- **The bound for the fading solution.** It is the same for all `B` of at most a given size, up to the factor `size B`. -/
theorem packet_small (B c : ℝ) : ‖packet B c‖ ≤ size B * (1 + c ^ 2)⁻¹ := by
  rw [packet, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_root_le B)).trans (fall_less B c)

/-- The bound for its slope. -/
theorem slope_small (B c : ℝ) : ‖slope B c‖ ≤ size B * (1 + c ^ 2)⁻¹ := by
  rw [slope, norm_mul, norm_mul, Complex.norm_I, one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_root_le _)).trans (fall_less B c)

/-- The bound `1 / (1 + c ^ 2)` has a finite sum over all `c`. -/
theorem bound_whole : Integrable fun c : ℝ => (1 + c ^ 2)⁻¹ := by
  have ct : Continuous fun c : ℝ => (1 + c ^ 2)⁻¹ := (by fun_prop : Continuous fun c : ℝ => 1 + c ^ 2).inv₀ fun c => by positivity
  refine ⟨ct.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have mono : Monotone fun n : ℕ => Ioc (-(n : ℝ)) n := fun m n mn => Ioc_subset_Ioc (neg_le_neg (by exact_mod_cast mn)) (by exact_mod_cast mn)
  have all : ⋃ n : ℕ, Ioc (-(n : ℝ)) n = univ := by
    refine eq_univ_of_forall fun c => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |c|
    exact mem_iUnion.mpr ⟨n, (abs_lt.mp hn).1, (abs_lt.mp hn).2.le⟩
  rw [← setLIntegral_univ, ← all, setLIntegral_iUnion_of_directed _ (directed_of_isDirected_le mono)]
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := Real.pi))
  have i : IntegrableOn (fun c : ℝ => ‖(1 + c ^ 2)⁻¹‖) (Ioc (-(n : ℝ)) n) := (ct.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun c => norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [← intervalIntegral.integral_of_le (by linarith)]
  have e : (fun c : ℝ => ‖(1 + c ^ 2)⁻¹‖) = fun c => (1 + c ^ 2)⁻¹ := funext fun c => by rw [Real.norm_of_nonneg (share_pos c).le]
  rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun c _ => Real.hasDerivAt_arctan' c) (ct.intervalIntegrable _ _)]
  have := Real.arctan_lt_pi_div_two (n : ℝ)
  have := Real.neg_pi_div_two_lt_arctan (-(n : ℝ))
  linarith

/-- The bound goes to zero where `c ^ 2` grows without end. -/
theorem share_far {l : Filter ℝ} (h : Tendsto (fun c : ℝ => c ^ 2) l atTop) : Tendsto (fun c : ℝ => (1 + c ^ 2)⁻¹) l (𝓝 0) :=
  (tendsto_atTop_add_const_left l 1 h).inv_tendsto_atTop

/-- The bound goes to zero for large positive `c`. -/
theorem share_up : Tendsto (fun c : ℝ => (1 + c ^ 2)⁻¹) atTop (𝓝 0) := share_far (tendsto_pow_atTop two_ne_zero)

/-- The bound goes to zero for large negative `c`. -/
theorem share_down : Tendsto (fun c : ℝ => (1 + c ^ 2)⁻¹) atBot (𝓝 0) := share_far (by simpa [Function.comp_def] using (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_neg_atBot_atTop)

section general
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The sum of the turns with the rates from zero to one. -/
noncomputable def wave (c : ℝ) : ℂ := ∫ t in (0 : ℝ)..1, turn (t * c)

/-- A weight that is never negative and is made of turns. -/
noncomputable def window (c : ℝ) : ℝ := ‖wave c‖ ^ 2

/-- A turn is continuous. -/
theorem turn_whole : Continuous turn := by
  unfold turn
  fun_prop

/-- The sum of the turns is continuous. -/
theorem wave_cont : Continuous wave :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun c t : ℝ => turn (t * c)) (turn_whole.comp (continuous_snd.mul continuous_fst)) 0 1

/-- The window is continuous. -/
theorem window_cont : Continuous window := wave_cont.norm.pow 2

/-- The sum of the turns has at most the size one. -/
theorem wave_le (c : ℝ) : ‖wave c‖ ≤ 1 := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := fun t : ℝ => turn (t * c)) (C := 1) fun t _ => (turn_norm _).le
  simpa using this

/-- The sum of the turns falls off like `2 / |c|`. -/
theorem wave_far (c : ℝ) : ‖wave c‖ * |c| ≤ 2 := by
  have d : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => turn (t * c)) (Complex.I * c * turn (t * c)) t := fun t _ => by
    simpa only [mul_comm c] using Anyroom.turn_moves c t
  have i : Continuous fun t : ℝ => Complex.I * c * turn (t * c) := continuous_const.mul (turn_whole.comp (by fun_prop))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt d (i.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at e
  have n := congrArg norm e
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at n
  have l := norm_sub_le (turn (1 * c)) (turn (0 * c))
  rw [turn_norm, turn_norm] at l
  rw [wave, mul_comm, n]
  linarith

/-- The window is below `5 / (1 + c ^ 2)`. -/
theorem window_le (c : ℝ) : window c ≤ 5 * (1 + c ^ 2)⁻¹ := by
  have a := wave_le c
  have b := wave_far c
  have n := norm_nonneg (wave c)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), window]
  have h1 : ‖wave c‖ ^ 2 ≤ 1 := pow_le_one₀ n a
  have h2 : (‖wave c‖ * |c|) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) b 2
  rw [mul_pow, sq_abs] at h2
  linarith

/-- The window is never negative. -/
theorem window_nonneg : 0 ≤ window := fun _ => sq_nonneg _

/-- The window has a finite sum. -/
theorem window_whole : Integrable window :=
  (bound_whole.const_mul 5).mono' window_cont.aestronglyMeasurable (Eventually.of_forall fun c => by
    rw [Real.norm_of_nonneg (window_nonneg c)]
    exact window_le c)

/-- The sum of the window is positive. -/
theorem window_pos : 0 < ∫ c, window c := by
  rw [integral_pos_iff_support_of_nonneg window_nonneg window_whole]
  refine window_cont.isOpen_support.measure_pos _ ⟨0, ?_⟩
  simp [window, wave, turn]

/-- The window is a sum of turns with the rates `t - s`. -/
theorem window_turns (c : ℝ) : ∫ p, turn (-p.1 * c) * turn (p.2 * c) ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1)) = (window c : ℂ) := by
  rw [integral_prod_mul (fun s : ℝ => turn (-s * c)) fun t : ℝ => turn (t * c)]
  have e : ∫ t in Ioc (0 : ℝ) 1, turn (t * c) = wave c := by rw [wave, intervalIntegral.integral_of_le zero_le_one]
  have e2 : ∫ s in Ioc (0 : ℝ) 1, turn (-s * c) = conj (wave c) := by
    rw [← e, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    change turn (-s * c) = conj (turn (s * c))
    rw [Anyroom.turn_conj, neg_mul]
  rw [e, e2, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, window]

/-- Two numbers between zero and one are almost never equal. -/
theorem diagonal_small : ∀ᵐ p ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1)), p.1 ≠ p.2 := by
  rw [ae_iff]
  have m : MeasurableSet {p : ℝ × ℝ | ¬p.1 ≠ p.2} := by
    simp only [ne_eq, not_not]
    exact measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.measure_prod_null m]
  refine Eventually.of_forall fun x => ?_
  have : Prod.mk x ⁻¹' {p : ℝ × ℝ | ¬p.1 ≠ p.2} = {x} := by
    ext y
    simp [eq_comm]
  change (volume.restrict (Ioc (0 : ℝ) 1)) (Prod.mk x ⁻¹' {p : ℝ × ℝ | ¬p.1 ≠ p.2}) = 0
  rw [this]
  simp

variable [CompleteSpace W]

/-- If no momentum other than zero is present, the window sees nothing. -/
theorem window_sees {g : ℝ → W} (gc : Continuous g) (gi : Integrable g) (z : ∀ k : ℝ, k ≠ 0 → ∫ c, turn (-k * c) • g c = 0) : ∫ c, (window c : ℂ) • g c = 0 := by
  let H : ℝ → ℝ × ℝ → W := fun c p => (turn (-p.1 * c) * turn (p.2 * c)) • g c
  have Hc : Continuous (Function.uncurry H) :=
    ((turn_whole.comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => -q.2.1 * q.1)).mul (turn_whole.comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 * q.1))).smul (gc.comp continuous_fst)
  have Hi : Integrable (Function.uncurry H) (volume.prod ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1)))) := by
    refine (gi.norm.comp_fst _).mono' Hc.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    change ‖(turn (-q.2.1 * q.1) * turn (q.2.2 * q.1)) • g q.1‖ ≤ ‖g q.1‖
    rw [norm_smul, norm_mul, turn_norm, turn_norm, one_mul, one_mul]
  have s := integral_integral_swap Hi
  have l : ∀ c, ∫ p, H c p ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1)) = (window c : ℂ) • g c := fun c => by
    rw [← window_turns c, ← integral_smul_const]
  simp only [l] at s
  rw [s]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [diagonal_small] with p hp
  have := z (p.1 - p.2) (sub_ne_zero.mpr hp)
  rw [Pi.zero_apply, ← this]
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  change (turn (-p.1 * c) * turn (p.2 * c)) • g c = _
  rw [← turn_add]
  congr 2
  ring

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
/-- A stretched function still has a finite sum. -/
theorem stretched {f : ℝ → W} (fi : Integrable f) {r : ℝ} (r0 : r ≠ 0) : Integrable fun c => f (r * c) := by
  have m : Integrable f (Measure.map (fun c => r * c) volume) := by
    rw [Real.map_volume_mul_left r0]
    exact fi.smul_measure ENNReal.ofReal_ne_top
  exact m.comp_measurable (measurable_const_mul r)

omit [CompleteSpace W] in
/-- A stretched function also has no momentum other than zero, if the function has none. -/
theorem stretched_zero {f : ℝ → W} (fc : Continuous f) {r : ℝ} (r0 : r ≠ 0) (z : ∀ k : ℝ, k ≠ 0 → ∫ c, turn (-k * c) • f c = 0) (k : ℝ) (k0 : k ≠ 0) : ∫ c, turn (-k * c) • f (r * c) = 0 := by
  let G : ℝ → W := fun y => turn (-(k / r) * y) • f y
  have Gc : Continuous G := (turn_cont' (k / r)).smul fc
  have e : ∫ c, G (r * c) = ∫ y, G y ∂Measure.map (fun c => r * c) volume :=
    (integral_map (measurable_const_mul r).aemeasurable Gc.aestronglyMeasurable).symm
  rw [Real.map_volume_mul_left r0, integral_smul_measure, z (k / r) (div_ne_zero k0 r0), smul_zero] at e
  have h : (fun c => turn (-k * c) • f (r * c)) = fun c => G (r * c) := funext fun c => by
    have : -k * c = -(k / r) * (r * c) := by field_simp
    simp only [G, this]
  rw [h]
  exact e

/-- If no momentum other than zero is present, the function is zero at the place zero. -/
theorem nothing_at_zero {f : ℝ → W} (fc : Continuous f) (fi : Integrable f) {C : ℝ} (fb : ∀ c, ‖f c‖ ≤ C) (z : ∀ k : ℝ, k ≠ 0 → ∫ c, turn (-k * c) • f c = 0) : f 0 = 0 := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have r0 : ∀ n, r n ≠ 0 := fun n => by positivity
  have each : ∀ n, ∫ c, (window c : ℂ) • f (r n * c) = 0 := fun n =>
    window_sees (fc.comp (continuous_const.mul continuous_id)) (stretched fi (r0 n)) (stretched_zero fc (r0 n) z)
  have t := tendsto_integral_of_dominated_convergence (F := fun n c => (window c : ℂ) • f (r n * c)) (f := fun c => (window c : ℂ) • f 0) (fun c => window c * C)
    (fun n => ((Complex.continuous_ofReal.comp window_cont).smul (fc.comp (continuous_const.mul continuous_id))).aestronglyMeasurable) (window_whole.mul_const C)
    (fun n => Eventually.of_forall fun c => by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (window_nonneg c)]
      exact mul_le_mul_of_nonneg_left (fb _) (window_nonneg c))
    (Eventually.of_forall fun c => by
      have : Tendsto (fun n => r n * c) atTop (𝓝 (0 * c)) := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const c
      rw [zero_mul] at this
      exact ((fc.tendsto 0).comp this).const_smul (window c : ℂ))
  simp only [each] at t
  have e := tendsto_nhds_unique t tendsto_const_nhds
  rw [integral_smul_const, integral_complex_ofReal] at e
  exact (smul_eq_zero.mp e).resolve_left (by exact_mod_cast window_pos.ne')

/-- **A function without any momentum other than zero is zero.** It must be continuous and bounded and have a finite sum. -/
theorem nothing {f : ℝ → W} (fc : Continuous f) (fi : Integrable f) {C : ℝ} (fb : ∀ c, ‖f c‖ ≤ C) (z : ∀ k : ℝ, k ≠ 0 → ∫ c, turn (-k * c) • f c = 0) (a : ℝ) : f a = 0 := by
  have := nothing_at_zero (f := fun c => f (c + a)) (fc.comp (continuous_id.add continuous_const)) (fi.comp_add_right a) (fun c => fb _) fun k k0 => by
    have e := integral_add_right_eq_self (μ := volume) (fun c => turn (-k * c) • f c) a
    rw [z k k0] at e
    have s : ∀ c, turn (-k * (c + a)) • f (c + a) = turn (-k * a) • (turn (-k * c) • f (c + a)) := fun c => by
      rw [smul_smul, ← turn_add]
      congr 2
      ring
    simp only [s] at e
    rw [integral_smul] at e
    exact (smul_eq_zero.mp e).resolve_left (norm_ne_zero_iff.mp (by rw [turn_norm]; exact one_ne_zero))
  simpa using this

/-- **A fading state that is not zero has a part that is not zero.** -/
theorem some_part {I : Set ℝ} {Ψ G : ℝ → ℝ → W} (F : Fades I Ψ G) {b : ℝ} (hb : b ∈ I) {a : ℝ} (ne : Ψ b a ≠ 0) : ∃ k : ℝ, k ≠ 0 ∧ part k Ψ b ≠ 0 := by
  by_contra no
  push_neg at no
  have fc : Continuous (Ψ b) := F.whole.comp_continuous (f := fun c : ℝ => (b, c)) (by fun_prop) (fun c => ⟨hb, mem_univ c⟩)
  have fi : Integrable (Ψ b) := by
    obtain ⟨B, iB, le⟩ := F.small
    exact iB.mono' fc.aestronglyMeasurable (Eventually.of_forall fun c => le b hb c)
  obtain ⟨C, hC⟩ : ∃ C, ∀ c, ‖Ψ b c‖ ≤ C := by
    have u := ((F.up b hb).norm.eventually (gt_mem_nhds (by simp : ‖(0 : W)‖ < 1)))
    have l := ((F.down b hb).norm.eventually (gt_mem_nhds (by simp : ‖(0 : W)‖ < 1)))
    obtain ⟨M, hM⟩ := eventually_atTop.mp u
    obtain ⟨m, hm⟩ := eventually_atBot.mp l
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := m) (b := M)).exists_bound_of_continuousOn fc.continuousOn
    refine ⟨max C 1, fun c => ?_⟩
    rcases le_total M c with h | h
    · exact (hM c h).le.trans (le_max_right _ _)
    rcases le_total c m with h' | h'
    · exact (hm c h').le.trans (le_max_right _ _)
    · exact (hC c ⟨h', h⟩).trans (le_max_left _ _)
  exact ne (nothing fc fi hC no a)

end general

/-- The sum of `f` over all `c`, with the turns that belong to the momentum `k`. -/
noncomputable def hand (f : ℝ → ℂ) (k : ℝ) : ℂ := ∫ c, turn (-k * c) * f c

/-- A function with a finite sum keeps it when it is turned. -/
theorem hand_whole {f : ℝ → ℂ} (fc : Continuous f) (fi : Integrable f) (k : ℝ) : Integrable fun c => turn (-k * c) * f c :=
  fi.norm.mono' ((turn_cont' k).mul fc).aestronglyMeasurable (Eventually.of_forall fun c => by rw [norm_mul, turn_norm, one_mul])

/-- The sum with turns respects addition. -/
theorem hand_add {f g : ℝ → ℂ} (fc : Continuous f) (fi : Integrable f) (gc : Continuous g) (gi : Integrable g) (k : ℝ) : hand (fun c => f c + g c) k = hand f k + hand g k := by
  rw [hand, hand, hand, ← integral_add (hand_whole fc fi k) (hand_whole gc gi k)]
  simp only [mul_add]

/-- The sum with turns respects fixed factors. -/
theorem hand_mul (f : ℝ → ℂ) (a : ℂ) (k : ℝ) : hand (fun c => a * f c) k = a * hand f k := by
  rw [hand, hand, ← integral_const_mul]
  simp only [mul_left_comm]

/-- The slope of a fading function belongs to `i k`. -/
theorem hand_slope {f f' : ℝ → ℂ} (d : ∀ c, HasDerivAt f (f' c) c) (c' : Continuous f') (fi : Integrable f) (i' : Integrable f') (u : Tendsto f atTop (𝓝 0)) (l : Tendsto f atBot (𝓝 0)) (k : ℝ) : hand f' k = Complex.I * k * hand f k := by
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun c => (d c).continuousAt
  have e : ∀ c, HasDerivAt (fun c => turn (-k * c) * f c) (turn (-k * c) * f' c - Complex.I * k * (turn (-k * c) * f c)) c := fun c =>
    ((turn_slope k c).mul (d c)).congr_deriv (by ring)
  have z : ∀ {m : Filter ℝ}, Tendsto f m (𝓝 0) → Tendsto (fun c => turn (-k * c) * f c) m (𝓝 0) := fun t => by
    rw [tendsto_zero_iff_norm_tendsto_zero] at t ⊢
    simpa only [norm_mul, turn_norm, one_mul] using t
  have i1 := hand_whole c' i' k
  have i2 := (hand_whole fc fi k).const_mul (Complex.I * k)
  have := adds_to_nothing e (i1.sub i2) (z u) (z l)
  rw [integral_sub i1 i2, integral_const_mul] at this
  exact sub_eq_zero.mp this

/-- The sum with turns is continuous in the momentum. -/
theorem hand_cont {f : ℝ → ℂ} (fc : Continuous f) (fi : Integrable f) : Continuous (hand f) := by
  refine continuous_of_dominated (bound := fun c => ‖f c‖) (fun k => (hand_whole fc fi k).aestronglyMeasurable) (fun k => Eventually.of_forall fun c => ?_) fi.norm (Eventually.of_forall fun c => ?_)
  · rw [norm_mul, turn_norm, one_mul]
  · exact (turn_whole.comp (by fun_prop)).mul continuous_const

/-- The change of a turn between two momenta. -/
theorem turn_steps (c k l : ℝ) : ∫ s in k..l, turn (-s * c) * (-Complex.I * c) = turn (-l * c) - turn (-k * c) := by
  have d : ∀ s ∈ uIcc k l, HasDerivAt (fun s : ℝ => turn (-s * c)) (turn (-s * c) * (-Complex.I * c)) s := fun s _ => by
    have e : (fun s : ℝ => turn (-s * c)) = fun s => turn (-c * s) := funext fun s => by rw [neg_mul, neg_mul, mul_comm]
    rw [e]
    refine (turn_slope c s).congr_deriv ?_
    rw [show -s * c = -c * s by ring]
    ring
  have i : Continuous fun s : ℝ => turn (-s * c) * (-Complex.I * c) := (turn_whole.comp (by fun_prop)).mul continuous_const
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt d (i.intervalIntegrable _ _)

/-- The change with the momentum belongs to `- i c`. -/
theorem hand_steps {f : ℝ → ℂ} (fc : Continuous f) (fi : Integrable f) (mi : Integrable fun c : ℝ => (-Complex.I * c) * f c) {k l : ℝ} (kl : k ≤ l) :
    hand f l - hand f k = ∫ s in k..l, hand (fun c : ℝ => (-Complex.I * c) * f c) s := by
  let J : ℝ → ℝ → ℂ := fun s c => turn (-s * c) * ((-Complex.I * c) * f c)
  have mc : Continuous fun c : ℝ => (-Complex.I * c) * f c := (continuous_const.mul Complex.continuous_ofReal).mul fc
  have Ji : Integrable (Function.uncurry J) ((volume.restrict (Ioc k l)).prod volume) := by
    refine (mi.norm.comp_snd _).mono' ((turn_whole.comp (by fun_prop : Continuous fun q : ℝ × ℝ => -q.1 * q.2)).mul (mc.comp continuous_snd)).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    change ‖turn (-q.1 * q.2) * ((-Complex.I * q.2) * f q.2)‖ ≤ _
    rw [norm_mul, turn_norm, one_mul]
  have s := integral_integral_swap Ji
  rw [intervalIntegral.integral_of_le kl]
  refine Eq.trans ?_ s.symm
  rw [hand, hand, ← integral_sub (hand_whole fc fi l) (hand_whole fc fi k)]
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  change turn (-l * c) * f c - turn (-k * c) * f c = ∫ s in Ioc k l, turn (-s * c) * ((-Complex.I * c) * f c)
  rw [← sub_mul, ← turn_steps, intervalIntegral.integral_of_le kl, ← integral_mul_const]
  simp only [mul_assoc]

/-- The slope of the sum with turns in the momentum. -/
theorem hand_moves {f : ℝ → ℂ} (fc : Continuous f) (fi : Integrable f) (mi : Integrable fun c : ℝ => (-Complex.I * c) * f c) (k : ℝ) :
    HasDerivAt (hand f) (hand (fun c : ℝ => (-Complex.I * c) * f c) k) k := by
  have mc : Continuous fun c : ℝ => (-Complex.I * c) * f c := (continuous_const.mul Complex.continuous_ofReal).mul fc
  have hc := hand_cont mc mi
  have d := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable k k) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add (hand f k)
  refine d.congr_of_eventuallyEq (Eventually.of_forall fun l => ?_)
  change hand f l = hand f k + ∫ s in k..l, hand (fun c : ℝ => (-Complex.I * c) * f c) s
  rcases le_total k l with h | h
  · rw [← hand_steps fc fi mi h]
    ring
  · rw [intervalIntegral.integral_symm, ← hand_steps fc fi mi h]
    ring

/-- How much of the momentum `k` the fading solution has. -/
noncomputable def share (k : ℝ) : ℂ := hand (packet 0) k

/-- The root of one is one. -/
theorem root_zero : root 0 = 1 := by simp [root]

/-- For `B = 0` the fading solution is the fading factor. -/
theorem packet_zero : packet 0 = fall 0 := funext fun c => by rw [packet, root_zero, inv_one, one_mul]

/-- The bound for `B = 0` has a finite sum. -/
theorem size_whole : Integrable fun c : ℝ => size 0 * (1 + c ^ 2)⁻¹ := bound_whole.const_mul _

/-- A continuous function below the bound has a finite sum. -/
theorem whole_of {f : ℝ → ℂ} (fc : Continuous f) (le : ∀ c, ‖f c‖ ≤ size 0 * (1 + c ^ 2)⁻¹) : Integrable f :=
  size_whole.mono' fc.aestronglyMeasurable (Eventually.of_forall le)

/-- A function below the bound goes to zero for large positive `c`. -/
theorem up_of {f : ℝ → ℂ} {B : ℝ} (le : ∀ c, ‖f c‖ ≤ size B * (1 + c ^ 2)⁻¹) : Tendsto f atTop (𝓝 0) :=
  squeeze_zero_norm le (by simpa using share_up.const_mul (size B))

/-- A function below the bound goes to zero for large negative `c`. -/
theorem down_of {f : ℝ → ℂ} {B : ℝ} (le : ∀ c, ‖f c‖ ≤ size B * (1 + c ^ 2)⁻¹) : Tendsto f atBot (𝓝 0) :=
  squeeze_zero_norm le (by simpa using share_down.const_mul (size B))

/-- A factor up to `1 + c ^ 2` does not spoil the fall. -/
theorem heavy {a : ℂ} {c : ℝ} (h : ‖a‖ ≤ 1 + c ^ 2) : ‖a * fall 0 c‖ ≤ size 0 * (1 + c ^ 2)⁻¹ := by
  rw [norm_mul]
  refine (mul_le_mul h (fall_small 0 c) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  have : (1 + c ^ 2) ≠ 0 := by positivity
  field_simp

/-- The root of `1 - i c` is continuous. -/
theorem back_cont : Continuous fun c : ℝ => root (-c) := root_cont.comp continuous_neg

/-- The fading factor for `B = 0` is continuous. -/
theorem fall0_cont : Continuous (fall 0) := by
  have h := fall_cont.comp (by fun_prop : Continuous fun c : ℝ => ((0 : ℝ), c))
  exact h

/-- The slope for `B = 0` is continuous. -/
theorem slope0_cont : Continuous (slope 0) := by
  have h := slope_cont.comp (by fun_prop : Continuous fun c : ℝ => ((0 : ℝ), c))
  exact h

/-- The square of the size of the root of `1 - i c` is at most `1 + c ^ 2`. -/
theorem back_le (c : ℝ) : ‖root (-c)‖ ^ 2 ≤ 1 + c ^ 2 := by simpa using root_norm_le (-c)

/-- The bound with the factor `i √(1 - i c)`. -/
theorem heavy1 (c : ℝ) : ‖Complex.I * root (-c) * fall 0 c‖ ≤ size 0 * (1 + c ^ 2)⁻¹ := heavy (by
  rw [norm_mul, Complex.norm_I, one_mul]
  nlinarith [back_le c, one_le_root (-c)])

/-- The bound with the factor `1 - i c`. -/
theorem heavy2 (c : ℝ) : ‖root (-c) ^ 2 * fall 0 c‖ ≤ size 0 * (1 + c ^ 2)⁻¹ := heavy (by
  rw [norm_pow]
  exact back_le c)

/-- The bound with the factor `- i c`. -/
theorem heavy3 (c : ℝ) : ‖(-Complex.I * c) * fall 0 c‖ ≤ size 0 * (1 + c ^ 2)⁻¹ := heavy (by
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [sq_abs c, sq_nonneg (|c| - 1)])

/-- The first of two slopes that give the equation for the shares. -/
theorem first_slope (c : ℝ) : HasDerivAt (fun c => root (-c) ^ 2 * fall 0 c) (Complex.I * root (-c) * fall 0 c + -Complex.I * fall 0 c) c := by
  have p : HasDerivAt (fun c => root (-c) ^ 2) (2 * root (-c) * -(Complex.I * (2 * root (-c))⁻¹)) c := ((root_back c).pow 2).congr_deriv (by push_cast; ring)
  refine (p.mul (fall_along 0 c)).congr_deriv ?_
  have := root_ne (-c)
  rw [root_zero]
  field_simp
  ring

/-- The second of two slopes that give the equation for the shares. -/
theorem second_slope (c : ℝ) : HasDerivAt (fun c => Complex.I * root (-c) * fall 0 c) (-1 * fall 0 c + -(Complex.I / 2) * slope 0 c) c := by
  refine (((root_back c).const_mul Complex.I).mul (fall_along 0 c)).congr_deriv ?_
  have := root_ne (-c)
  rw [root_zero, slope]
  field_simp
  linear_combination (2 * root (-c) * fall 0 c) * Complex.I_sq

/-- **The equation for the shares of the momenta.** -/
theorem share_moves (k : ℝ) : ∃ s, HasDerivAt share s k ∧ (k : ℂ) ^ 2 * s = (1 - 3 / 2 * k - k ^ 2) * share k := by
  have fc := fall0_cont
  have le := fall_less 0
  have fi := whole_of fc le
  have sc := slope0_cont
  have si := whole_of sc (slope_small 0)
  have c1 : Continuous fun c => Complex.I * root (-c) * fall 0 c := (continuous_const.mul back_cont).mul fc
  have c2 : Continuous fun c => root (-c) ^ 2 * fall 0 c := (back_cont.pow 2).mul fc
  have c3 : Continuous fun c : ℝ => (-Complex.I * c) * fall 0 c := (continuous_const.mul Complex.continuous_ofReal).mul fc
  have i1 := whole_of c1 heavy1
  have i2 := whole_of c2 heavy2
  have i3 := whole_of c3 heavy3
  have e0 : hand (slope 0) k = Complex.I * k * hand (fall 0) k := by
    have d : ∀ c, HasDerivAt (fall 0) (slope 0 c) c := fun c => by
      rw [← packet_zero]
      exact packet_along 0 c
    exact hand_slope d sc fi si (up_of le) (down_of le) k
  have e1 := hand_slope first_slope (c1.add (continuous_const.mul fc)) i2 (i1.add (fi.const_mul _)) (up_of heavy2) (down_of heavy2) k
  have e2 := hand_slope second_slope ((continuous_const.mul fc).add (continuous_const.mul sc)) i1 ((fi.const_mul _).add (si.const_mul _)) (up_of heavy1) (down_of heavy1) k
  rw [hand_add c1 i1 (continuous_const.mul fc) (fi.const_mul _), hand_mul] at e1
  rw [hand_add (continuous_const.mul fc) (fi.const_mul _) (continuous_const.mul sc) (si.const_mul _), hand_mul, hand_mul, e0] at e2
  have e3 : hand (fun c => root (-c) ^ 2 * fall 0 c) k = hand (fall 0) k + hand (fun c : ℝ => (-Complex.I * c) * fall 0 c) k := by
    rw [← hand_add fc fi c3 i3]
    congr 1
    funext c
    rw [root_sq]
    push_cast
    ring
  rw [e3] at e1
  have sh : share = hand (fall 0) := funext fun k => by rw [share, packet_zero]
  rw [sh]
  refine ⟨_, hand_moves fc fi i3 k, ?_⟩
  generalize hand (fall 0) k = F at *
  generalize hand (fun c : ℝ => (-Complex.I * c) * fall 0 c) k = s at *
  generalize hand (fun c => Complex.I * root (-c) * fall 0 c) k = H at *
  have e4 : H = Complex.I * k * (F + s) + Complex.I * F := by linear_combination e1
  rw [e4] at e2
  linear_combination e2 + ((k : ℂ) ^ 2 * (F + s) + k * F + k / 2 * F) * Complex.I_sq

/-- The shares of the momenta are bounded. -/
theorem share_le_one : ∃ C : ℝ, ∀ k, ‖share k‖ ≤ C := by
  refine ⟨∫ c, ‖packet 0 c‖, fun k => (norm_integral_le_integral_norm _).trans (le_of_eq ?_)⟩
  simp only [norm_mul, turn_norm, one_mul]

/-- A combination that does not change with the momentum. -/
noncomputable def still (k : ℝ) : ℂ := share k ^ 2 * ((k ^ 3 * Real.exp (2 * k + 2 * k⁻¹) : ℝ) : ℂ)

/-- The combination `still` has the slope zero. -/
theorem still_moves {k : ℝ} (k0 : k ≠ 0) : HasDerivAt still 0 k := by
  obtain ⟨s, d, e⟩ := share_moves k
  have g : HasDerivAt (fun k : ℝ => k ^ 3 * Real.exp (2 * k + 2 * k⁻¹)) ((3 * k ^ 2 + k ^ 3 * (2 - 2 * (k ^ 2)⁻¹)) * Real.exp (2 * k + 2 * k⁻¹)) k := by
    have i := (((hasDerivAt_id k).const_mul 2).add ((hasDerivAt_inv k0).const_mul 2)).exp
    have p : HasDerivAt (fun k : ℝ => k ^ 3) (3 * k ^ 2) k := by simpa using hasDerivAt_pow 3 k
    refine (p.mul i).congr_deriv ?_
    simp only [id, Pi.add_apply]
    ring
  have p : HasDerivAt (fun k => share k ^ 2) (2 * share k * s) k := (d.pow 2).congr_deriv (by push_cast; ring)
  refine (p.mul g.ofReal_comp).congr_deriv ?_
  have kc : (k : ℂ) ≠ 0 := by exact_mod_cast k0
  have es : s = (1 - 3 / 2 * k - k ^ 2) * share k / (k : ℂ) ^ 2 := by
    rw [← e]
    field_simp
  rw [es]
  push_cast
  field_simp
  ring

/-- The combination `still` is the same for all positive momenta, and the same for all negative momenta. -/
theorem still_same {J : Set ℝ} (o : IsOpen J) (c : IsPreconnected J) (z : ∀ k ∈ J, k ≠ 0) {k l : ℝ} (hk : k ∈ J) (hl : l ∈ J) : still k = still l :=
  o.is_const_of_deriv_eq_zero c (fun x hx => (still_moves (z x hx)).differentiableAt.differentiableWithinAt) (fun x hx => (still_moves (z x hx)).deriv) hk hl

/-- Negative momenta are not present. -/
theorem share_neg {k : ℝ} (k0 : k < 0) : share k = 0 := by
  obtain ⟨C, hC⟩ := share_le_one
  have b : ∀ l : ℝ, l < 0 → ‖still k‖ ≤ C ^ 2 * |l ^ 3| := fun l hl => by
    rw [still_same isOpen_Iio isPreconnected_Iio (fun x hx => (mem_Iio.mp hx).ne) k0 hl, still, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have e : Real.exp (2 * l + 2 * l⁻¹) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [inv_lt_zero.mpr hl])
    have h1 : ‖share l‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC l) 2
    exact mul_le_mul h1 (mul_le_of_le_one_right (abs_nonneg _) e) (by positivity) (sq_nonneg C)
  have t : Tendsto (fun l : ℝ => C ^ 2 * |l ^ 3|) (𝓝[<] 0) (𝓝 0) := by
    have : Continuous fun l : ℝ => C ^ 2 * |l ^ 3| := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have z : ‖still k‖ ≤ 0 := ge_of_tendsto t (eventually_mem_nhdsWithin.mono fun l hl => b l hl)
  have z' := norm_le_zero_iff.mp z
  rw [still] at z'
  refine pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp z').resolve_right ?_)
  exact_mod_cast mul_ne_zero (pow_ne_zero 3 k0.ne) (Real.exp_pos _).ne'

/-- **The fading solution contains every positive momentum, and no other.** -/
theorem share_ne_iff (k : ℝ) : share k ≠ 0 ↔ 0 < k := by
  constructor
  · intro h
    rcases lt_trichotomy k 0 with n | n | n
    · exact absurd (share_neg n) h
    · obtain ⟨s, _, e⟩ := share_moves k
      rw [n] at e h
      simp at e
      exact absurd e.symm h
    · exact n
  · intro k0 h
    have all : ∀ l : ℝ, l ≠ 0 → share l = 0 := fun l l0 => by
      rcases lt_or_gt_of_ne l0 with n | n
      · exact share_neg n
      have e := still_same isOpen_Ioi isPreconnected_Ioi (fun x hx => (mem_Ioi.mp hx).ne') n k0
      rw [still, still, h, zero_pow two_ne_zero, zero_mul] at e
      refine pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp e).resolve_right ?_)
      exact_mod_cast mul_ne_zero (pow_ne_zero 3 n.ne') (Real.exp_pos _).ne'
    have c : Continuous (packet 0) := by
      rw [packet_zero]
      exact fall0_cont
    have b : ∀ c, ‖packet 0 c‖ ≤ size 0 := fun c => (packet_small 0 c).trans (mul_le_of_le_one_right (size_nonneg 0) (share_le c))
    exact packet_ne 0 0 (nothing c (whole_of c (packet_small 0)) b all 0)

/-- The equation and the fall of `packet` itself, for `B` in a bounded set. -/
theorem packet_solves (I : Set ℝ) : Solves 1 (fun _ => (0 : ℂ →L[ℂ] ℂ)) I packet slope where
  along b _ c := packet_along b c
  inward b _ c := by simpa using slope_inward b c

/-- The fading solution fades in the sense of `Insidehole`, for bounded `B`. -/
theorem packet_fades (R : ℝ) : Fades (Ioo (-R) R) packet slope where
  whole := packet_cont.continuousOn
  small := by
    refine ⟨fun c => size R * (1 + c ^ 2)⁻¹, bound_whole.const_mul _, fun b hb c => (packet_small b c).trans (mul_le_mul_of_nonneg_right ?_ (share_pos c).le)⟩
    have : b ^ 2 ≤ R ^ 2 := by nlinarith [hb.1, hb.2]
    unfold size
    gcongr
  slope b _ := by
    have c : Continuous (slope b) := by
      have h := slope_cont.comp (by fun_prop : Continuous fun c : ℝ => (b, c))
      exact h
    exact (bound_whole.const_mul (size b)).mono' c.aestronglyMeasurable (Eventually.of_forall (slope_small b))
  up b _ := up_of (packet_small b)
  down b _ := down_of (packet_small b)

/-- **The parts of the fading solution.** They only turn with `B`. -/
theorem packet_part {k : ℝ} (k0 : k ≠ 0) (B : ℝ) : ∫ c, turn (-k * c) * packet B c = turn (-(1 / k) * B) * share k := by
  have m : ∀ b, HasDerivAt (part k packet) (-Complex.I * (1 / k) * part k packet b) b := fun b => by
    have hb : b ∈ Ioo (-(|b| + 1)) (|b| + 1) := abs_lt.mp (by linarith)
    refine (moves continuous_const isOpen_Ioo ordConnected_Ioo (packet_solves _) (packet_fades _) k0 hb).congr_deriv ?_
    simp [pull]
    ring
  have d : ∀ b, HasDerivAt (fun b => turn (1 / k * b) * part k packet b) 0 b := fun b =>
    ((Anyroom.turn_moves (1 / k) b).mul (m b)).congr_deriv (by push_cast; ring)
  have e := is_const_of_deriv_eq_zero (fun b => (d b).differentiableAt) (fun b => (d b).deriv) B 0
  have z : part k packet 0 = share k := rfl
  have t0 : turn (1 / k * 0) = 1 := by simp [turn]
  simp only [z, t0, one_mul] at e
  change part k packet B = _
  rw [← e, ← mul_assoc, ← turn_add, show 1 / k * B + -(1 / k) * B = 0 by ring, show turn 0 = 1 by simp [turn], one_mul]

section content
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {ι : Type*} [Fintype ι]

/-- What a content with the energy `e` adds up to between the sizes `a` and `b`. -/
noncomputable def depth (κ : ℝ) (e : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ s in a..b, κ * (κ - e s)

/-- **The fading state.** The content has the levels `w j` with the energies `e j`, which may depend on the size `b` of the sphere. -/
noncomputable def state (κ : ℝ) (e : ι → ℝ → ℝ) (w : ι → W) (a b c : ℝ) : W := ∑ j, packet (depth κ (e j) a b) c • w j

/-- Its slope in `c`. -/
noncomputable def stateSlope (κ : ℝ) (e : ι → ℝ → ℝ) (w : ι → W) (a b c : ℝ) : W := ∑ j, slope (depth κ (e j) a b) c • w j

/-- The slope of `depth` in the size of the sphere. -/
theorem depth_moves (κ : ℝ) {e : ℝ → ℝ} (ec : Continuous e) (a b : ℝ) : HasDerivAt (depth κ e a) (κ * (κ - e b)) b := by
  have c : Continuous fun s => κ * (κ - e s) := continuous_const.mul (continuous_const.sub ec)
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable a b) (c.stronglyMeasurableAtFilter _ _) c.continuousAt

/-- `depth` is continuous in the size of the sphere. -/
theorem depth_cont (κ : ℝ) {e : ℝ → ℝ} (ec : Continuous e) (a : ℝ) : Continuous (depth κ e a) :=
  continuous_iff_continuousAt.mpr fun b => (depth_moves κ ec a b).continuousAt

/-- For an energy that does not depend on the size, this is `κ (κ - e) (b - a)`. -/
theorem depth_even (κ e a b : ℝ) : depth κ (fun _ => e) a b = κ * (κ - e) * (b - a) := by
  rw [depth, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- **The state solves the equation without time.** -/
theorem state_solves (κ : ℝ) {h : ℝ → W →L[ℂ] W} {I : Set ℝ} {e : ι → ℝ → ℝ} (ec : ∀ j, Continuous (e j)) {w : ι → W} (hw : ∀ b ∈ I, ∀ j, h b (w j) = (e j b : ℂ) • w j) (a : ℝ) :
    Solves κ h I (state κ e w a) (stateSlope κ e w a) where
  along b _ c := HasDerivAt.fun_sum fun j _ => (packet_along _ c).smul_const (w j)
  inward b hb c := by
    have d : ∀ j, HasDerivAt (fun b => slope (depth κ (e j) a b) c) ((κ * (κ - e j b) : ℝ) • packet (depth κ (e j) a b) c) b := fun j =>
      (slope_inward (depth κ (e j) a b) c).scomp b (depth_moves κ (ec j) a b)
    refine (HasDerivAt.fun_sum fun j _ => (d j).smul_const (w j)).congr_deriv ?_
    rw [state, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hw b hb j, Complex.real_smul]
    push_cast
    module

/-- **The state fades,** evenly for all sizes in a bounded interval. -/
theorem state_fades (κ : ℝ) {e : ι → ℝ → ℝ} (ec : ∀ j, Continuous (e j)) (w : ι → W) (a p q : ℝ) :
    Fades (Ioo p q) (state κ e w a) (stateSlope κ e w a) where
  whole := by
    have : Continuous fun x : ℝ × ℝ => ∑ j, packet (depth κ (e j) a x.1) x.2 • w j := continuous_finset_sum _ fun j _ =>
      (packet_cont.comp (((depth_cont κ (ec j) a).comp continuous_fst).prodMk continuous_snd)).smul continuous_const
    exact this.continuousOn
  small := by
    have sc : Continuous size := by unfold size; fun_prop
    have bd : ∀ j, ∃ M, ∀ b ∈ Icc p q, ‖size (depth κ (e j) a b)‖ ≤ M := fun j =>
      (isCompact_Icc (a := p) (b := q)).exists_bound_of_continuousOn (sc.comp (depth_cont κ (ec j) a)).continuousOn
    choose M hM using bd
    refine ⟨fun c => ∑ j, M j * (1 + c ^ 2)⁻¹ * ‖w j‖, integrable_finset_sum _ fun j _ => (bound_whole.const_mul (M j)).mul_const _, fun b hb c => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)⟩
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ((packet_small _ c).trans (mul_le_mul_of_nonneg_right ?_ (share_pos c).le)) (norm_nonneg _)
    exact (le_abs_self _).trans (hM j b (Ioo_subset_Icc_self hb))
  slope b _ := by
    refine integrable_finset_sum _ fun j _ => Integrable.smul_const ?_ (w j)
    have c : Continuous (slope (depth κ (e j) a b)) := by
      have h := slope_cont.comp (by fun_prop : Continuous fun c : ℝ => (depth κ (e j) a b, c))
      exact h
    exact (bound_whole.const_mul _).mono' c.aestronglyMeasurable (Eventually.of_forall (slope_small _))
  up b _ := by
    have := tendsto_finset_sum (Finset.univ : Finset ι) fun j _ => (up_of (packet_small (depth κ (e j) a b))).smul_const (w j)
    simpa [state] using this
  down b _ := by
    have := tendsto_finset_sum (Finset.univ : Finset ι) fun j _ => (down_of (packet_small (depth κ (e j) a b))).smul_const (w j)
    simpa [state] using this

/-- **There are fading solutions.** The interval `I = (p, q)` is any bounded one. The content is any one with finitely many fixed levels `w j`, whose energies `e j b` may depend on the size of the sphere. -/
theorem there_are (κ p q a : ℝ) {h : ℝ → W →L[ℂ] W} {e : ι → ℝ → ℝ} (ec : ∀ j, Continuous (e j)) {w : ι → W} (hw : ∀ b ∈ Ioo p q, ∀ j, h b (w j) = (e j b : ℂ) • w j) :
    Solves κ h (Ioo p q) (state κ e w a) (stateSlope κ e w a) ∧ Fades (Ioo p q) (state κ e w a) (stateSlope κ e w a) :=
  ⟨state_solves κ ec hw a, state_fades κ ec w a p q⟩

/-- The same for energies that do not depend on the size, written out. -/
theorem there_are_even (κ p q : ℝ) {h : ℝ → W →L[ℂ] W} {e : ι → ℝ} {w : ι → W} (hw : ∀ b ∈ Ioo p q, ∀ j, h b (w j) = (e j : ℂ) • w j) :
    Solves κ h (Ioo p q) (fun b c => ∑ j, packet (κ * (κ - e j) * b) c • w j) (fun b c => ∑ j, slope (κ * (κ - e j) * b) c • w j) ∧
      Fades (Ioo p q) (fun b c => ∑ j, packet (κ * (κ - e j) * b) c • w j) (fun b c => ∑ j, slope (κ * (κ - e j) * b) c • w j) := by
  have := there_are κ p q 0 (e := fun j _ => e j) (fun j => continuous_const) hw
  have e1 : state κ (fun j _ => e j) w 0 = fun b c => ∑ j, packet (κ * (κ - e j) * b) c • w j := by
    funext b c
    simp only [state, depth_even, sub_zero]
  have e2 : stateSlope κ (fun j _ => e j) w 0 = fun b c => ∑ j, slope (κ * (κ - e j) * b) c • w j := by
    funext b c
    simp only [stateSlope, depth_even, sub_zero]
  rwa [e1, e2] at this

variable [CompleteSpace W]

/-- **The stories of these solutions, written out.** In the part with the momentum `k` each level only turns, and the weight `share k` is the same for all levels. -/
theorem state_part (κ : ℝ) (e : ι → ℝ → ℝ) (w : ι → W) (a : ℝ) {k : ℝ} (k0 : k ≠ 0) (b : ℝ) :
    part k (state κ e w a) b = share k • ∑ j, turn (-(1 / k) * depth κ (e j) a b) • w j := by
  have c : ∀ B, Continuous (packet B) := fun B => by
    have h := packet_cont.comp (by fun_prop : Continuous fun c : ℝ => (B, c))
    exact h
  have i : ∀ B, Integrable fun c => turn (-k * c) * packet B c := fun B =>
    hand_whole (c B) ((bound_whole.const_mul (size B)).mono' (c B).aestronglyMeasurable (Eventually.of_forall (packet_small B))) k
  have s : ∀ c, turn (-k * c) • state κ e w a b c = ∑ j, (turn (-k * c) * packet (depth κ (e j) a b) c) • w j := fun c => by
    simp only [state, Finset.smul_sum, smul_smul]
  rw [part]
  simp only [s]
  rw [integral_finset_sum _ fun j _ => (i _).smul_const (w j), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_const, packet_part k0, smul_smul, mul_comm]

/-- **The solutions are not empty.** If the levels are independent, the part with the momentum `k` is not zero exactly for the positive `k`, at every size. For `0 < κ` this includes `k = κ`. -/
theorem not_empty [Nonempty ι] (κ : ℝ) (e : ι → ℝ → ℝ) {w : ι → W} (wi : LinearIndependent ℂ w) (a : ℝ) {k : ℝ} (k0 : k ≠ 0) (b : ℝ) :
    part k (state κ e w a) b ≠ 0 ↔ 0 < k := by
  rw [state_part κ e w a k0 b, smul_ne_zero_iff, share_ne_iff, and_iff_left_iff_imp]
  intro _ z
  obtain ⟨j⟩ := ‹Nonempty ι›
  have := Fintype.linearIndependent_iff.mp wi _ z j
  exact norm_ne_zero_iff.mp (by rw [turn_norm]; exact one_ne_zero) this

/-- **The content really changes with the size of the sphere.** If two levels have different energies at the size `b`, then the state of the content at every other size near `b` is another one. It is not the same state with another factor. -/
theorem changes {κ : ℝ} (κ0 : κ ≠ 0) {e : ι → ℝ → ℝ} (ec : ∀ j, Continuous (e j)) {w : ι → W} (wi : LinearIndependent ℂ w) (a : ℝ) {k : ℝ} (k0 : 0 < k) {b : ℝ} {i j : ι} (ne : e i b ≠ e j b) :
    ∀ᶠ b' in 𝓝[≠] b, ∀ z : ℂ, part k (state κ e w a) b' ≠ z • part k (state κ e w a) b := by
  have dd : HasDerivAt (fun s => depth κ (e i) a s - depth κ (e j) a s) (κ * (κ - e i b) - κ * (κ - e j b)) b := (depth_moves κ (ec i) a b).sub (depth_moves κ (ec j) a b)
  have d : HasDerivAt (fun s => turn (-(1 / k) * (depth κ (e i) a s - depth κ (e j) a s))) ((κ * (κ - e i b) - κ * (κ - e j b)) • (Complex.I * (-(1 / k) : ℝ) * turn (-(1 / k) * (depth κ (e i) a b - depth κ (e j) a b)))) b :=
    HasDerivAt.scomp (g₁ := fun x : ℝ => turn (-(1 / k) * x)) b (Anyroom.turn_moves (-(1 / k)) (depth κ (e i) a b - depth κ (e j) a b)) dd
  have tn : ∀ x, turn x ≠ 0 := fun x => norm_ne_zero_iff.mp (by rw [turn_norm]; exact one_ne_zero)
  have d0 : (κ * (κ - e i b) - κ * (κ - e j b)) • (Complex.I * ((-(1 / k) : ℝ) : ℂ) * turn (-(1 / k) * (depth κ (e i) a b - depth κ (e j) a b))) ≠ 0 := by
    refine smul_ne_zero ?_ (mul_ne_zero (mul_ne_zero Complex.I_ne_zero ?_) (tn _))
    · rw [show κ * (κ - e i b) - κ * (κ - e j b) = κ * (e j b - e i b) by ring]
      exact mul_ne_zero κ0 (sub_ne_zero.mpr ne.symm)
    · exact_mod_cast neg_ne_zero.mpr (one_div_ne_zero k0.ne')
  filter_upwards [d.eventually_ne (c := turn (-(1 / k) * (depth κ (e i) a b - depth κ (e j) a b))) d0] with b' hb' z h
  rw [state_part κ e w a k0.ne' b', state_part κ e w a k0.ne' b, smul_comm z] at h
  have h' := smul_right_injective W ((share_ne_iff k).mpr k0) h
  rw [Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h'
  simp only [smul_smul, ← sub_smul] at h'
  have each := fun l => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp wi _ h' l)
  have split : ∀ s, turn (-(1 / k) * (depth κ (e i) a s - depth κ (e j) a s)) * turn (-(1 / k) * depth κ (e j) a s) = turn (-(1 / k) * depth κ (e i) a s) := fun s => by
    rw [← turn_add]
    congr 1
    ring
  have z0 : z ≠ 0 := fun h0 => tn _ ((each i).trans (by rw [h0, zero_mul]))
  refine hb' (mul_right_cancel₀ (mul_ne_zero z0 (tn (-(1 / k) * depth κ (e j) a b))) ?_)
  rw [← each j, split b', each i, ← split b, each j]
  ring

/-- **An example with two levels.** The content has two levels, one with the energy zero and one with the energy one. There is a fading solution, all its parts with a positive momentum are there, and in each of them the content changes at every size of the sphere. -/
theorem two_levels {κ : ℝ} (κ0 : κ ≠ 0) (p q : ℝ) :
    ∃ (h : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (Ψ G : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)), adjoint h = h ∧ Solves κ (fun _ => h) (Ioo p q) Ψ G ∧ Fades (Ioo p q) Ψ G ∧
      ∀ k > 0, ∀ b, part k Ψ b ≠ 0 ∧ ∀ᶠ b' in 𝓝[≠] b, ∀ z : ℂ, part k Ψ b' ≠ z • part k Ψ b := by
  let w : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun j => EuclideanSpace.single j 1
  have o : Orthonormal ℂ w := EuclideanSpace.orthonormal_single
  let h : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (innerSL ℂ (w 1)).smulRight (w 1)
  have hx : ∀ x, h x = ⟪w 1, x⟫_ℂ • w 1 := fun x => rfl
  let e : Fin 2 → ℝ → ℝ := fun j _ => j.val
  have ec : ∀ j, Continuous (e j) := fun j => continuous_const
  have hw : ∀ b ∈ Ioo p q, ∀ j, (fun _ : ℝ => h) b (w j) = (e j b : ℂ) • w j := fun b _ j => by
    change h (w j) = _
    rw [hx, orthonormal_iff_ite.mp o 1 j]
    fin_cases j <;> simp [e]
  obtain ⟨S, F⟩ := there_are κ p q 0 ec hw
  refine ⟨h, state κ e w 0, stateSlope κ e w 0, ?_, S, F, fun k k0 b => ⟨(not_empty κ e o.linearIndependent 0 k0.ne' b).mpr k0, changes κ0 ec o.linearIndependent 0 k0 (i := 0) (j := 1) (by simp [e])⟩⟩
  refine ((eq_adjoint_iff h h).mpr fun x y => ?_).symm
  rw [hx, hx, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

end content

#print axioms root_sq
#print axioms root_re_pos
#print axioms root_ne
#print axioms root_parts
#print axioms root_norm_sq
#print axioms one_le_root
#print axioms root_norm_le
#print axioms root_moves
#print axioms root_cont
#print axioms fall_cont
#print axioms packet_cont
#print axioms slope_cont
#print axioms packet_ne
#print axioms root_back
#print axioms fall_along
#print axioms packet_along
#print axioms slope_inward
#print axioms inv_root_le
#print axioms size_nonneg
#print axioms root_product
#print axioms fall_small
#print axioms share_le
#print axioms share_pos
#print axioms fall_less
#print axioms packet_small
#print axioms slope_small
#print axioms bound_whole
#print axioms share_far
#print axioms share_up
#print axioms share_down
#print axioms turn_whole
#print axioms wave_cont
#print axioms window_cont
#print axioms wave_le
#print axioms wave_far
#print axioms window_le
#print axioms window_nonneg
#print axioms window_whole
#print axioms window_pos
#print axioms window_turns
#print axioms diagonal_small
#print axioms window_sees
#print axioms stretched
#print axioms stretched_zero
#print axioms nothing_at_zero
#print axioms nothing
#print axioms some_part
#print axioms hand_whole
#print axioms hand_add
#print axioms hand_mul
#print axioms hand_slope
#print axioms hand_cont
#print axioms turn_steps
#print axioms hand_steps
#print axioms hand_moves
#print axioms root_zero
#print axioms packet_zero
#print axioms size_whole
#print axioms whole_of
#print axioms up_of
#print axioms down_of
#print axioms heavy
#print axioms back_cont
#print axioms fall0_cont
#print axioms slope0_cont
#print axioms back_le
#print axioms heavy1
#print axioms heavy2
#print axioms heavy3
#print axioms first_slope
#print axioms second_slope
#print axioms share_moves
#print axioms share_le_one
#print axioms still_moves
#print axioms still_same
#print axioms share_neg
#print axioms share_ne_iff
#print axioms packet_solves
#print axioms packet_fades
#print axioms packet_part
#print axioms depth_moves
#print axioms depth_cont
#print axioms depth_even
#print axioms state_solves
#print axioms state_fades
#print axioms there_are
#print axioms there_are_even
#print axioms state_part
#print axioms not_empty
#print axioms changes
#print axioms two_levels
end Holepacket
