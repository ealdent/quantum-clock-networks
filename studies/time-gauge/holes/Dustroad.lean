import Heavyroad
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.MonotoneContinuity

/- **The exact path of a black hole that is filled with matter at rest.**

Inside of a black hole space has two sizes: the sphere `b = r - s` and the stretch `a` of the tube, with `c = a ^ 2 * b`. Matter at rest fills the tube evenly and has the total energy `κ μ / a`. In the equation without time the main terms cancel if the phase `κ σ` obeys `σ_s σ_c = 1 - μ √(b / c)`.

**What is proved.**
* `phase` is an exact solution of this equation, for every `μ ≥ 0` and every `q > 0`. It uses `fall`, the inverse of the explicit function `pull` (`fall_is`). The slopes are `phaseS` and `phaseC` (`phase_s`, `phase_c`, `phase_road`).
* For every bounded energy `H` Schrödinger's equation has a solution `U` (`life_is`), and it keeps lengths if `H` is self-adjoint (`life_keeps`).
* A body at rest with the energy `H` has a story along this solution: `U` at the proper time since the sphere had its largest size, for each mass (`ride`). The story obeys all lines of `Heavyroad.Ride` on a rectangle of sizes, with the energy `√(b / c) • H` of the body.
* At each size of the sphere the mass grows with `c` (`mass_moves`).
* The path is the one of relativity (`known`), and it is a path that belongs to `phase` (`on_path`).

**What is not proved.** The file says nothing about the states that solve the equation without time. It only gives the phase and the story that theorems about such states need. The rectangle must satisfy `T < r` and `μ ^ 2 * r < c₀`, so the sphere stays larger than zero and the sizes stay away from the moment when the sphere is largest, where the speed `t` is zero. Without matter this moment is the horizon. With matter there is no horizon: the stretch of the tube is then `μ > 0`, and the space goes on before this moment. So with matter the space is the inside of a black hole only in the limit `μ = 0`. It is the space of Kantowski and Sachs with dust. `H` is bounded. The matter is at rest and even along the tube. Of the equations of Einstein, `known` states the two that have no second slopes, and does not derive them from a metric. -/
namespace Dustroad
open scoped InnerProductSpace
open Set ContinuousLinearMap Topology

section scalars

/-- The proper time since the sphere had its largest size, in units of the mass, as a function of the speed `t` with which the sphere shrinks. -/
noncomputable def age (t : ℝ) : ℝ := Real.arctan t + t / (1 + t ^ 2)

/-- The stretch of the tube as a function of the speed `t` with which the sphere shrinks. The energy of the matter is `κ μ / a`, and `q` is a free constant of the solution. -/
noncomputable def pull (μ q t : ℝ) : ℝ := μ * (1 + t * Real.arctan t) + q * t

/-- The slope of `pull`. -/
noncomputable def pull' (μ q t : ℝ) : ℝ := μ * age t + q

theorem one_sq (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

/-- The slope of `age`. -/
theorem age_slope (t : ℝ) : HasDerivAt age (2 / (1 + t ^ 2) ^ 2) t := by
  have n := (one_sq t).ne'
  have h := (Real.hasDerivAt_arctan t).add ((hasDerivAt_id t).div (((hasDerivAt_id t).pow 2).const_add 1) n)
  refine h.congr_deriv ?_
  simp only [id, Pi.pow_apply]
  field_simp
  push_cast
  ring

theorem age_zero : age 0 = 0 := by simp [age]

theorem age_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ age t :=
  add_nonneg (Real.arctan_nonneg.2 h) (div_nonneg h (one_sq t).le)

/-- `pull'` is the slope of `pull`. -/
theorem pull_slope (μ q t : ℝ) : HasDerivAt (pull μ q) (pull' μ q t) t := by
  have h := ((((hasDerivAt_id t).mul (Real.hasDerivAt_arctan t)).const_add 1).const_mul μ).add ((hasDerivAt_id t).const_mul q)
  refine h.congr_deriv ?_
  simp only [id, pull', age]
  ring

/-- The identity that connects `pull` with its slope. -/
theorem pull_eq (μ q t : ℝ) : pull μ q t * (1 + t ^ 2) - μ = t * pull' μ q t * (1 + t ^ 2) := by
  have n := (one_sq t).ne'
  simp only [pull, pull', age]
  field_simp
  ring

theorem pull'_pos {μ q t : ℝ} (μ0 : 0 ≤ μ) (q0 : 0 < q) (h : 0 ≤ t) : 0 < pull' μ q t :=
  add_pos_of_nonneg_of_pos (mul_nonneg μ0 (age_nonneg h)) q0

theorem pull_mono {μ q : ℝ} (μ0 : 0 ≤ μ) (q0 : 0 < q) : StrictMonoOn (pull μ q) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun t _ => (pull_slope μ q t).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ici] at ht
  rw [(pull_slope μ q t).deriv]
  exact pull'_pos μ0 q0 (le_of_lt ht)

theorem pull_zero (μ q : ℝ) : pull μ q 0 = μ := by simp [pull]

/-- On `t > 0` the function `pull` has an inverse. It is defined for all `a > μ`, it is positive, and its slope is one over the slope of `pull`. -/
theorem fall_is {μ q : ℝ} (μ0 : 0 ≤ μ) (q0 : 0 < q) : ∃ f : ℝ → ℝ, ∀ a, μ < a → 0 < f a ∧ pull μ q (f a) = a ∧ HasDerivAt f (pull' μ q (f a))⁻¹ a := by
  have ex : ∀ a, μ < a → ∃ t, 0 < t ∧ pull μ q t = a := fun a ha => by
    have p : 0 < (a - μ) / q := div_pos (sub_pos.2 ha) q0
    have c : ContinuousOn (pull μ q) (Icc 0 ((a - μ) / q)) := fun t _ => (pull_slope μ q t).continuousAt.continuousWithinAt
    have top : a ≤ pull μ q ((a - μ) / q) := by
      have e : q * ((a - μ) / q) = a - μ := by field_simp
      have := mul_nonneg μ0 (mul_nonneg p.le (Real.arctan_nonneg.2 p.le))
      simp only [pull]
      rw [e]
      linarith
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc p.le c ⟨by rw [pull_zero]; exact ha.le, top⟩
    refine ⟨t, lt_of_le_of_ne ht.1 ?_, e⟩
    rintro rfl
    rw [pull_zero] at e
    exact ha.ne e
  choose! f f0 fe using ex
  have inv : ∀ t, 0 < t → μ < pull μ q t ∧ f (pull μ q t) = t := fun t ht => by
    have l : μ < pull μ q t := by
      have := pull_mono μ0 q0 (mem_Ici.2 le_rfl) (mem_Ici.2 ht.le) ht
      rwa [pull_zero] at this
    exact ⟨l, (pull_mono μ0 q0).injOn (mem_Ici.2 (f0 _ l).le) (mem_Ici.2 ht.le) (fe _ l)⟩
  have mono : StrictMonoOn f (Ioi μ) := fun a ha b hb ab => by
    by_contra h
    have := (pull_mono μ0 q0).monotoneOn (mem_Ici.2 (f0 b hb).le) (mem_Ici.2 (f0 a ha).le) (not_lt.1 h)
    rw [fe a ha, fe b hb] at this
    exact absurd ab (not_lt.2 this)
  refine ⟨f, fun a ha => ⟨f0 a ha, fe a ha, ?_⟩⟩
  have im : Ioi 0 ⊆ f '' Ioi μ := fun t ht => ⟨pull μ q t, (inv t ht).1, (inv t ht).2⟩
  have c : ContinuousAt f a := mono.continuousAt_of_image_mem_nhds (Ioi_mem_nhds ha) (Filter.mem_of_superset (Ioi_mem_nhds (f0 a ha)) im)
  exact (pull_slope μ q (f a)).of_local_left_inverse c (pull'_pos μ0 q0 (f0 a ha).le).ne' (Filter.mem_of_superset (Ioi_mem_nhds ha) fe)

open Classical in
/-- The inverse of `pull` on `t > 0`: the speed with which the sphere shrinks, as a function of the stretch of the tube. -/
noncomputable def fall (μ q : ℝ) : ℝ → ℝ := if h : 0 ≤ μ ∧ 0 < q then (fall_is h.1 h.2).choose else 0

theorem fall_spec {μ q : ℝ} (μ0 : 0 ≤ μ) (q0 : 0 < q) {a : ℝ} (ha : μ < a) : 0 < fall μ q a ∧ pull μ q (fall μ q a) = a ∧ HasDerivAt (fall μ q) (pull' μ q (fall μ q a))⁻¹ a := by
  have e : fall μ q = (fall_is μ0 q0).choose := dif_pos ⟨μ0, q0⟩
  rw [e]
  exact (fall_is μ0 q0).choose_spec a ha

/-- `fall` undoes `pull` on `t > 0`. -/
theorem fall_pull {μ q t : ℝ} (μ0 : 0 ≤ μ) (q0 : 0 < q) (ht : 0 < t) : μ < pull μ q t ∧ fall μ q (pull μ q t) = t := by
  have l : μ < pull μ q t := by
    have := pull_mono μ0 q0 (mem_Ici.2 le_rfl) (mem_Ici.2 ht.le) ht
    rwa [pull_zero] at this
  have s := fall_spec μ0 q0 l
  exact ⟨l, (pull_mono μ0 q0).injOn (mem_Ici.2 s.1.le) (mem_Ici.2 ht.le) s.2.1⟩

theorem age_smooth : ContDiff ℝ 1 age := by
  have := fun t => (one_sq t).ne'
  unfold age
  exact Real.contDiff_arctan.add (contDiff_id.div (by fun_prop) this)

theorem fall_smooth {μ q : ℝ} (μ0 : 0 ≤ μ) (q0 : 0 < q) {a : ℝ} (ha : μ < a) : ContDiffAt ℝ 1 (fall μ q) a := by
  refine contDiffAt_one_iff.2 ⟨fun a => smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ) (pull' μ q (fall μ q a))⁻¹, Ioi μ, Ioi_mem_nhds ha, fun x hx => ?_, fun x hx => (fall_spec μ0 q0 hx).2.2.hasFDerivAt⟩
  have s := fall_spec μ0 q0 hx
  have c : ContinuousAt (fun a => (pull' μ q (fall μ q a))⁻¹) x := by
    refine ContinuousAt.inv₀ ?_ (pull'_pos μ0 q0 s.1.le).ne'
    exact ((age_smooth.continuous.continuousAt.comp s.2.2.continuousAt).const_mul μ).add continuousAt_const
  exact (ContinuousAt.comp (g := smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)) (ContinuousLinearMap.continuous _).continuousAt c).continuousWithinAt

/-- The stretch of the tube, `a = √(c / b)` with `b = r - s`. -/
noncomputable def stretch (r s c : ℝ) : ℝ := √(c / (r - s))

/-- The speed with which the sphere shrinks, at the sizes `s` and `c`. -/
noncomputable def speed (μ q r s c : ℝ) : ℝ := fall μ q (stretch r s c)

/-- The phase of the sizes of space, divided by `κ`. -/
noncomputable def phase (μ q r s c : ℝ) : ℝ := (r - s) * (stretch r s c * speed μ q r s c - (stretch r s c - μ) / speed μ q r s c)

/-- The slope of `phase` in `s`. -/
noncomputable def phaseS (μ q r s c : ℝ) : ℝ := (stretch r s c - μ) / speed μ q r s c

/-- The slope of `phase` in `c`. -/
noncomputable def phaseC (μ q r s c : ℝ) : ℝ := speed μ q r s c / stretch r s c

/-- The mass of the black hole that passes through the sizes `s` and `c`. -/
noncomputable def mass (μ q r s c : ℝ) : ℝ := (r - s) * (1 + speed μ q r s c ^ 2)

/-- The proper time since the sphere had its largest size, at the sizes `s` and `c`, for a body at rest. -/
noncomputable def since (μ q r s c : ℝ) : ℝ := mass μ q r s c * age (speed μ q r s c)

/-- The factor in the amplitude that comes from the spreading of the paths. -/
noncomputable def thick (μ q r s c : ℝ) : ℝ := (√(pull' μ q (speed μ q r s c)))⁻¹

/-- The sizes for which the solution is defined: the sphere has a positive size, and the stretch of the tube is larger than `μ`. -/
def Within (μ r s c : ℝ) : Prop := s < r ∧ 0 < c ∧ μ < stretch r s c

/-- All sizes of the rectangle are allowed, if `μ ^ 2 * r < c₀`. -/
theorem within_of {μ r T c₀ s c : ℝ} (μ0 : 0 ≤ μ) (c0 : 0 < c₀) (Tr : T < r) (small : μ ^ 2 * r < c₀) (hs : s ∈ Icc 0 T) (hc : c₀ ≤ c) : Within μ r s c := by
  have b0 : 0 < r - s := by linarith [hs.2]
  refine ⟨by linarith, c0.trans_le hc, (Real.lt_sqrt μ0).2 ((lt_div_iff₀ b0).2 ?_)⟩
  nlinarith [mul_nonneg (sq_nonneg μ) hs.1]

variable {μ q r s c : ℝ}

theorem speed_spec (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r s c) : 0 < speed μ q r s c ∧ pull μ q (speed μ q r s c) = stretch r s c :=
  ⟨(fall_spec μ0 q0 w.2.2).1, (fall_spec μ0 q0 w.2.2).2.1⟩

theorem stretch_sq (w : Within μ r s c) : stretch r s c ^ 2 * (r - s) = c := by
  have b0 : 0 < r - s := sub_pos.2 w.1
  rw [stretch, Real.sq_sqrt (div_pos w.2.1 b0).le]
  field_simp

theorem stretch_pos (w : Within μ r s c) : 0 < stretch r s c := Real.sqrt_pos.2 (div_pos w.2.1 (sub_pos.2 w.1))

/-- The factor `√(b / c)` of the equation is one over the stretch. -/
theorem root_eq (r s c : ℝ) : √((r - s) / c) = (stretch r s c)⁻¹ := by
  rw [stretch, ← Real.sqrt_inv, inv_div]

theorem stretch_c (w : Within μ r s c) : HasDerivAt (stretch r s) (1 / (2 * stretch r s c * (r - s))) c := by
  have b0 : 0 < r - s := sub_pos.2 w.1
  refine (((hasDerivAt_id c).div_const (r - s)).sqrt (div_pos w.2.1 b0).ne').congr_deriv ?_
  have := (stretch_pos w).ne'
  change 1 / (r - s) / (2 * stretch r s c) = _
  field_simp

theorem stretch_s (w : Within μ r s c) : HasDerivAt (fun s => stretch r s c) (stretch r s c / (2 * (r - s))) s := by
  have b0 : 0 < r - s := sub_pos.2 w.1
  refine (((hasDerivAt_const s c).div ((hasDerivAt_id s).const_sub r) b0.ne').sqrt (div_pos w.2.1 b0).ne').congr_deriv ?_
  have a0 := (stretch_pos w).ne'
  change (0 * (r - s) - c * -1) / (r - s) ^ 2 / (2 * stretch r s c) = _
  have e := stretch_sq w
  field_simp
  linarith

theorem speed_c (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r s c) : HasDerivAt (speed μ q r s) ((pull' μ q (speed μ q r s c))⁻¹ * (1 / (2 * stretch r s c * (r - s)))) c :=
  (fall_spec μ0 q0 w.2.2).2.2.comp c (stretch_c w)

theorem speed_s (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r s c) : HasDerivAt (fun s => speed μ q r s c) ((pull' μ q (speed μ q r s c))⁻¹ * (stretch r s c / (2 * (r - s)))) s :=
  (fall_spec μ0 q0 w.2.2).2.2.comp s (stretch_s w)

/-- The slope of the mass, if `b` changes at the rate `b'` and the stretch at the rate `a'`. -/
noncomputable def massX (μ q b t b' a' : ℝ) : ℝ := b' * (1 + t ^ 2) + 2 * b * t * a' / pull' μ q t

/-- The slope of the proper time, in the same sense. -/
noncomputable def sinceX (μ q b t b' a' : ℝ) : ℝ := massX μ q b t b' a' * age t + 2 * b * a' / ((1 + t ^ 2) * pull' μ q t)

/-- The slope of `thick`, in the same sense. -/
noncomputable def thickX (μ q t a' : ℝ) : ℝ := -((√(pull' μ q t))⁻¹ * (μ * a' / (pull' μ q t ^ 2 * (1 + t ^ 2) ^ 2)))

section chain
variable {b t : ℝ → ℝ} {b' a' x : ℝ}

theorem mass_x (hb : HasDerivAt b b' x) (ht : HasDerivAt t ((pull' μ q (t x))⁻¹ * a') x) : HasDerivAt (fun x => b x * (1 + t x ^ 2)) (massX μ q (b x) (t x) b' a') x := by
  refine (hb.mul ((ht.pow 2).const_add 1)).congr_deriv ?_
  simp only [massX, Pi.pow_apply]
  push_cast
  ring

theorem since_x (hb : HasDerivAt b b' x) (ht : HasDerivAt t ((pull' μ q (t x))⁻¹ * a') x) : HasDerivAt (fun x => b x * (1 + t x ^ 2) * age (t x)) (sinceX μ q (b x) (t x) b' a') x := by
  refine ((mass_x hb ht).mul ((age_slope (t x)).comp x ht)).congr_deriv ?_
  have := (one_sq (t x)).ne'
  have e : b x * (1 + t x ^ 2) * (2 / (1 + t x ^ 2) ^ 2 * ((pull' μ q (t x))⁻¹ * a')) = 2 * b x * a' / ((1 + t x ^ 2) * pull' μ q (t x)) := by
    rw [div_eq_mul_inv _ ((1 + t x ^ 2) * _), mul_inv]
    field_simp
  rw [sinceX, ← e]
  rfl

theorem thick_x (g0 : 0 < pull' μ q (t x)) (ht : HasDerivAt t ((pull' μ q (t x))⁻¹ * a') x) : HasDerivAt (fun x => (√(pull' μ q (t x)))⁻¹) (thickX μ q (t x) a') x := by
  have g : HasDerivAt (fun x => pull' μ q (t x)) (μ * (2 / (1 + t x ^ 2) ^ 2 * ((pull' μ q (t x))⁻¹ * a'))) x := (((age_slope (t x)).comp x ht).const_mul μ).add_const q
  have r0 := Real.sqrt_pos.2 g0
  refine ((g.sqrt g0.ne').inv r0.ne').congr_deriv ?_
  have := (one_sq (t x)).ne'
  rw [Real.sq_sqrt g0.le, thickX]
  field_simp

end chain

/-- The energy `μ` in terms of the stretch, the speed and the slope of `pull`. -/
theorem energy_eq (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r s c) : μ = (stretch r s c - speed μ q r s c * pull' μ q (speed μ q r s c)) * (1 + speed μ q r s c ^ 2) := by
  have := pull_eq μ q (speed μ q r s c)
  rw [(speed_spec μ0 q0 w).2] at this
  linarith

/-- The slope of the phase in `s`. -/
theorem phase_s (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r s c) : HasDerivAt (fun s => phase μ q r s c) (phaseS μ q r s c) s := by
  have a := stretch_s w
  have t := speed_s μ0 q0 w
  have t0 := (speed_spec μ0 q0 w).1
  have b0 : 0 < r - s := sub_pos.2 w.1
  have g0 := pull'_pos μ0 q0 t0.le
  have e := energy_eq μ0 q0 w
  refine (((hasDerivAt_id s).const_sub r).mul ((a.mul t).sub ((a.sub_const μ).div t t0.ne'))).congr_deriv ?_
  simp only [phaseS, id, Pi.mul_apply, Pi.sub_apply, Pi.div_apply]
  generalize pull' μ q (speed μ q r s c) = g at *
  generalize speed μ q r s c = t at *
  generalize stretch r s c = a at *
  generalize r - s = b at *
  clear a t w
  subst e
  field_simp
  ring

/-- The slope of the phase in `c`. -/
theorem phase_c (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r s c) : HasDerivAt (phase μ q r s) (phaseC μ q r s c) c := by
  have a := stretch_c w
  have a0 := stretch_pos w
  have t := speed_c μ0 q0 w
  have t0 := (speed_spec μ0 q0 w).1
  have b0 : 0 < r - s := sub_pos.2 w.1
  have g0 := pull'_pos μ0 q0 t0.le
  have e := energy_eq μ0 q0 w
  refine (((a.mul t).sub ((a.sub_const μ).div t t0.ne')).const_mul (r - s)).congr_deriv ?_
  simp only [phaseC]
  generalize pull' μ q (speed μ q r s c) = g at *
  generalize speed μ q r s c = t at *
  generalize stretch r s c = a at *
  generalize r - s = b at *
  clear a t w
  subst e
  field_simp
  ring

/-- The mixed slope of the phase. -/
noncomputable def phaseSC (μ q r s c : ℝ) : ℝ := μ / (2 * stretch r s c * (r - s) * (1 + speed μ q r s c ^ 2) * pull' μ q (speed μ q r s c))

theorem phase_sc (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r s c) : HasDerivAt (phaseS μ q r s) (phaseSC μ q r s c) c := by
  have a := stretch_c w
  have a0 := stretch_pos w
  have t := speed_c μ0 q0 w
  have t0 := (speed_spec μ0 q0 w).1
  have b0 : 0 < r - s := sub_pos.2 w.1
  have g0 := pull'_pos μ0 q0 t0.le
  have e := energy_eq μ0 q0 w
  refine ((a.sub_const μ).div t t0.ne').congr_deriv ?_
  simp only [phaseSC]
  generalize pull' μ q (speed μ q r s c) = g at *
  generalize speed μ q r s c = t at *
  generalize stretch r s c = a at *
  generalize r - s = b at *
  clear a t w
  subst e
  field_simp
  ring

/-- The equation of relativity for the sizes of space (Hamilton and Jacobi). -/
theorem phase_road (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r s c) : phaseS μ q r s c * phaseC μ q r s c = 1 - μ * √((r - s) / c) := by
  have a0 := stretch_pos w
  have t0 := (speed_spec μ0 q0 w).1
  rw [root_eq, phaseS, phaseC]
  field_simp

/-- The slope of the mass in `s`. -/
noncomputable def massS (μ q r s c : ℝ) : ℝ := massX μ q (r - s) (speed μ q r s c) (-1) (stretch r s c / (2 * (r - s)))
/-- The slope of the mass in `c`. -/
noncomputable def massC (μ q r s c : ℝ) : ℝ := massX μ q (r - s) (speed μ q r s c) 0 (1 / (2 * stretch r s c * (r - s)))
/-- The slope of the proper time in `s`. -/
noncomputable def sinceS (μ q r s c : ℝ) : ℝ := sinceX μ q (r - s) (speed μ q r s c) (-1) (stretch r s c / (2 * (r - s)))
/-- The slope of the proper time in `c`. -/
noncomputable def sinceC (μ q r s c : ℝ) : ℝ := sinceX μ q (r - s) (speed μ q r s c) 0 (1 / (2 * stretch r s c * (r - s)))
/-- The slope of `thick` in `s`. -/
noncomputable def thickS (μ q r s c : ℝ) : ℝ := thickX μ q (speed μ q r s c) (stretch r s c / (2 * (r - s)))
/-- The slope of `thick` in `c`. -/
noncomputable def thickC (μ q r s c : ℝ) : ℝ := thickX μ q (speed μ q r s c) (1 / (2 * stretch r s c * (r - s)))

theorem mass_s (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r s c) : HasDerivAt (fun s => mass μ q r s c) (massS μ q r s c) s :=
  mass_x ((hasDerivAt_id s).const_sub r) (speed_s μ0 q0 w)
theorem mass_c (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r s c) : HasDerivAt (mass μ q r s) (massC μ q r s c) c :=
  mass_x (hasDerivAt_const c (r - s)) (speed_c μ0 q0 w)
theorem since_s (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r s c) : HasDerivAt (fun s => since μ q r s c) (sinceS μ q r s c) s :=
  since_x ((hasDerivAt_id s).const_sub r) (speed_s μ0 q0 w)
theorem since_c (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r s c) : HasDerivAt (since μ q r s) (sinceC μ q r s c) c :=
  since_x (hasDerivAt_const c (r - s)) (speed_c μ0 q0 w)
theorem thick_s (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r s c) : HasDerivAt (fun s => thick μ q r s c) (thickS μ q r s c) s :=
  thick_x (pull'_pos μ0 q0 (speed_spec μ0 q0 w).1.le) (speed_s μ0 q0 w)
theorem thick_c (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r s c) : HasDerivAt (thick μ q r s) (thickC μ q r s c) c :=
  thick_x (pull'_pos μ0 q0 (speed_spec μ0 q0 w).1.le) (speed_c μ0 q0 w)

/-- The mass stays the same along the paths that belong to the phase. -/
theorem mass_along (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r s c) : phaseC μ q r s c * massS μ q r s c + phaseS μ q r s c * massC μ q r s c = 0 := by
  have a0 := stretch_pos w
  have t0 := (speed_spec μ0 q0 w).1
  have b0 : 0 < r - s := sub_pos.2 w.1
  have g0 := pull'_pos μ0 q0 t0.le
  have e := energy_eq μ0 q0 w
  simp only [phaseC, phaseS, massS, massC, massX]
  generalize pull' μ q (speed μ q r s c) = g at *
  generalize speed μ q r s c = t at *
  generalize stretch r s c = a at *
  generalize r - s = b at *
  clear w
  subst e
  field_simp
  ring

/-- Along these paths the proper time grows at the rate `1 / a`. -/
theorem since_along (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r s c) : phaseC μ q r s c * sinceS μ q r s c + phaseS μ q r s c * sinceC μ q r s c = (stretch r s c)⁻¹ := by
  have a0 := stretch_pos w
  have t0 := (speed_spec μ0 q0 w).1
  have b0 : 0 < r - s := sub_pos.2 w.1
  have g0 := pull'_pos μ0 q0 t0.le
  have e := energy_eq μ0 q0 w
  have m := mass_along μ0 q0 w
  have split : phaseC μ q r s c * sinceS μ q r s c + phaseS μ q r s c * sinceC μ q r s c = (phaseC μ q r s c * massS μ q r s c + phaseS μ q r s c * massC μ q r s c) * age (speed μ q r s c) + (phaseC μ q r s c * (2 * (r - s) * (stretch r s c / (2 * (r - s))) / ((1 + speed μ q r s c ^ 2) * pull' μ q (speed μ q r s c))) + phaseS μ q r s c * (2 * (r - s) * (1 / (2 * stretch r s c * (r - s))) / ((1 + speed μ q r s c ^ 2) * pull' μ q (speed μ q r s c)))) := by
    simp only [sinceS, sinceC, massS, massC, sinceX]
    ring
  rw [split, m, zero_mul, zero_add]
  simp only [phaseC, phaseS]
  generalize pull' μ q (speed μ q r s c) = g at *
  generalize speed μ q r s c = t at *
  generalize stretch r s c = a at *
  generalize r - s = b at *
  clear w split m
  subst e
  field_simp
  ring

/-- The factor `thick` makes up for the spreading of these paths. -/
theorem thick_along (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r s c) : phaseC μ q r s c * thickS μ q r s c + phaseS μ q r s c * thickC μ q r s c + phaseSC μ q r s c * thick μ q r s c = 0 := by
  have a0 := stretch_pos w
  have t0 := (speed_spec μ0 q0 w).1
  have b0 : 0 < r - s := sub_pos.2 w.1
  have g0 := pull'_pos μ0 q0 t0.le
  have e := energy_eq μ0 q0 w
  simp only [phaseC, phaseS, phaseSC, thickS, thickC, thickX, thick]
  generalize (√(pull' μ q (speed μ q r s c)))⁻¹ = A
  generalize pull' μ q (speed μ q r s c) = g at *
  generalize speed μ q r s c = t at *
  generalize stretch r s c = a at *
  generalize r - s = b at *
  clear w
  have h : a * t ^ 2 + (a - μ) = t * g * (1 + t ^ 2) := by linarith
  have k : t / a * -(A * (μ * (a / (2 * b)) / (g ^ 2 * (1 + t ^ 2) ^ 2))) + (a - μ) / t * -(A * (μ * (1 / (2 * a * b)) / (g ^ 2 * (1 + t ^ 2) ^ 2))) + μ / (2 * a * b * (1 + t ^ 2) * g) * A = -(A * μ) / (2 * a * b * t * g ^ 2 * (1 + t ^ 2) ^ 2) * (a * t ^ 2 + (a - μ) - t * g * (1 + t ^ 2)) := by
    field_simp
    ring
  rw [k, h, sub_self, mul_zero]

/-- The slope of the mass in `c` is the slope of the phase times the square of `thick`. -/
theorem massC_eq (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r s c) : massC μ q r s c = phaseC μ q r s c * thick μ q r s c ^ 2 := by
  have a0 := stretch_pos w
  have b0 : 0 < r - s := sub_pos.2 w.1
  have g0 := pull'_pos μ0 q0 (speed_spec μ0 q0 w).1.le
  rw [thick, inv_pow, Real.sq_sqrt g0.le, massC, massX, phaseC]
  field_simp
  ring

end scalars

section smooth
variable {a t : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {μ q r : ℝ}

/-- A function of both sizes with one continuous derivative has a continuous slope in `c`. -/
theorem slope_of {F : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} (h : ∀ p ∈ S, ContDiffAt ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2) p) :
    ∃ F' : ℝ → ℝ → ℝ, ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) S ∧ ∀ s c, (s, c) ∈ S → HasDerivAt (F s) (F' s c) c := by
  refine ⟨fun s c => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (s, c) (0, 1), fun p hp => ?_, fun s c hc => ?_⟩
  · have := (h p hp).fderiv_right (m := 0) (by norm_num)
    exact (this.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  · have d := ((h _ hc).differentiableAt (by norm_num)).hasFDerivAt
    exact d.comp_hasDerivAt c ((hasDerivAt_const c s).prodMk (hasDerivAt_id c))

theorem age_at (ht : ContDiffAt ℝ 1 t p) : ContDiffAt ℝ 1 (fun p => age (t p)) p := age_smooth.contDiffAt.comp p ht

theorem pull'_at (ht : ContDiffAt ℝ 1 t p) : ContDiffAt ℝ 1 (fun p => pull' μ q (t p)) p := (contDiffAt_const.mul (age_at ht)).add contDiffAt_const

theorem massX_at {b b' a' : ℝ × ℝ → ℝ} (ht : ContDiffAt ℝ 1 t p) (g0 : pull' μ q (t p) ≠ 0) (hb : ContDiffAt ℝ 1 b p) (hb' : ContDiffAt ℝ 1 b' p) (ha' : ContDiffAt ℝ 1 a' p) :
    ContDiffAt ℝ 1 (fun p => massX μ q (b p) (t p) (b' p) (a' p)) p :=
  (hb'.mul (contDiffAt_const.add (ht.pow 2))).add ((((contDiffAt_const.mul hb).mul ht).mul ha').div (pull'_at ht) g0)

theorem sinceX_at {b b' a' : ℝ × ℝ → ℝ} (ht : ContDiffAt ℝ 1 t p) (g0 : pull' μ q (t p) ≠ 0) (hb : ContDiffAt ℝ 1 b p) (hb' : ContDiffAt ℝ 1 b' p) (ha' : ContDiffAt ℝ 1 a' p) :
    ContDiffAt ℝ 1 (fun p => sinceX μ q (b p) (t p) (b' p) (a' p)) p :=
  ((massX_at ht g0 hb hb' ha').mul (age_at ht)).add (((contDiffAt_const.mul hb).mul ha').div ((contDiffAt_const.add (ht.pow 2)).mul (pull'_at ht)) (mul_ne_zero (one_sq _).ne' g0))

theorem thick_at (ht : ContDiffAt ℝ 1 t p) (g0 : 0 < pull' μ q (t p)) : ContDiffAt ℝ 1 (fun p => (√(pull' μ q (t p)))⁻¹) p :=
  ((pull'_at ht).sqrt g0.ne').inv (Real.sqrt_pos.2 g0).ne'

theorem thickX_at {a' : ℝ × ℝ → ℝ} (ht : ContDiffAt ℝ 1 t p) (g0 : 0 < pull' μ q (t p)) (ha' : ContDiffAt ℝ 1 a' p) :
    ContDiffAt ℝ 1 (fun p => thickX μ q (t p) (a' p)) p :=
  ((thick_at ht g0).mul ((contDiffAt_const.mul ha').div (((pull'_at ht).pow 2).mul ((contDiffAt_const.add (ht.pow 2)).pow 2)) (mul_ne_zero (pow_ne_zero 2 g0.ne') (pow_ne_zero 2 (one_sq _).ne')))).neg

theorem width_at : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => r - p.1) p := contDiffAt_const.sub contDiffAt_fst

theorem stretch_at (w : Within μ r p.1 p.2) : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => stretch r p.1 p.2) p :=
  (contDiffAt_snd.div width_at (sub_pos.2 w.1).ne').sqrt (div_pos w.2.1 (sub_pos.2 w.1)).ne'

theorem speed_at (μ0 : 0 ≤ μ) (q0 : 0 < q) (w : Within μ r p.1 p.2) : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => speed μ q r p.1 p.2) p :=
  (fall_smooth μ0 q0 w.2.2).comp p (stretch_at w)

theorem slopeS_at (w : Within μ r p.1 p.2) : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => stretch r p.1 p.2 / (2 * (r - p.1))) p :=
  (stretch_at w).div (contDiffAt_const.mul width_at) (mul_pos two_pos (sub_pos.2 w.1)).ne'

theorem slopeC_at (w : Within μ r p.1 p.2) : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => 1 / (2 * stretch r p.1 p.2 * (r - p.1))) p :=
  contDiffAt_const.div ((contDiffAt_const.mul (stretch_at w)).mul width_at) (mul_pos (mul_pos two_pos (stretch_pos w)) (sub_pos.2 w.1)).ne'

end smooth

section story
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **The law of the body has a solution.** For every bounded energy `H` there is a family `U` that starts at the identity and obeys Schrödinger's equation `U' = -i H U`. -/
theorem life_is [CompleteSpace W] (H : W →L[ℂ] W) : ∃ U : ℝ → W →L[ℂ] W, U 0 = ContinuousLinearMap.id ℂ W ∧ ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t := by
  refine ⟨fun t => NormedSpace.exp ℝ (t • (-(Complex.I • H))), ?_, fun t => ?_⟩
  · simp only [zero_smul, NormedSpace.exp_zero]
    rfl
  · refine (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-(Complex.I • H)) t).congr_deriv ?_
    ext x
    simp

/-- The value of `U` at a moving time and on a moving vector. -/
theorem moves {H : W →L[ℂ] W} {U : ℝ → W →L[ℂ] W} (Ut : ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t) {τ : ℝ → ℝ} {v : ℝ → W} {τ' x : ℝ} {v' : W} (hτ : HasDerivAt τ τ' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun x => U (τ x) (v x)) (τ' • (-(Complex.I • H)) (U (τ x) (v x)) + U (τ x) v') x := by
  have u : HasDerivAt (fun x => (U (τ x)).restrictScalars ℝ) ((τ' • -(Complex.I • (H ∘L U (τ x)))).restrictScalars ℝ) x :=
    (restrictScalarsL ℂ W W ℝ ℝ).hasFDerivAt.comp_hasDerivAt x ((Ut (τ x)).scomp x hτ)
  exact u.clm_apply hv

/-- **The law of the body keeps lengths**, if the energy is self-adjoint. -/
theorem life_keeps [CompleteSpace W] {H : W →L[ℂ] W} (Hs : adjoint H = H) {U : ℝ → W →L[ℂ] W} (U0 : U 0 = ContinuousLinearMap.id ℂ W) (Ut : ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t) (t : ℝ) (x : W) : ‖U t x‖ = ‖x‖ := by
  have d : ∀ t, HasDerivAt (fun t => ⟪U t x, U t x⟫_ℂ) 0 t := fun t => by
    have h := moves Ut (hasDerivAt_id t) (hasDerivAt_const t x)
    refine (h.inner ℂ h).congr_deriv ?_
    have s : ⟪H (U t x), U t x⟫_ℂ = ⟪U t x, H (U t x)⟫_ℂ := by rw [← adjoint_inner_right, Hs]
    simp only [id, one_smul, map_zero, add_zero, neg_apply, smul_apply, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, s, Complex.conj_I]
    ring
  have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  simp only [U0, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K] at e
  have e' : ‖U t x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e'

/-- The slope of a story `f • U τ (ξ M)`, if `f`, `τ` and `M` have the slopes `f'`, `τ'` and `M'`. -/
noncomputable def tale (H : W →L[ℂ] W) (U : ℝ → W →L[ℂ] W) (ξ ξ₁ : ℝ → W) (f τ M f' τ' M' : ℝ) : W :=
  f' • U τ (ξ M) + (f * τ') • (-(Complex.I • H)) (U τ (ξ M)) + (f * M') • U τ (ξ₁ M)

theorem tale_is {H : W →L[ℂ] W} {U : ℝ → W →L[ℂ] W} (Ut : ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t) {ξ ξ₁ : ℝ → W} (d : ∀ n, HasDerivAt ξ (ξ₁ n) n) {f τ M : ℝ → ℝ} {f' τ' M' x : ℝ}
    (hf : HasDerivAt f f' x) (hτ : HasDerivAt τ τ' x) (hM : HasDerivAt M M' x) : HasDerivAt (fun x => f x • U (τ x) (ξ (M x))) (tale H U ξ ξ₁ (f x) (τ x) (M x) f' τ' M') x := by
  refine (hf.smul (moves Ut hτ ((d (M x)).scomp x hM))).congr_deriv ?_
  have e : U (τ x) (M' • ξ₁ (M x)) = M' • U (τ x) (ξ₁ (M x)) := (U (τ x)).map_smul_of_tower M' _
  simp only [tale, e, Function.comp_apply]
  module

/-- The slope of a slope of a story. -/
theorem tale_twice {H : W →L[ℂ] W} {U : ℝ → W →L[ℂ] W} (Ut : ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t) {ξ ξ₁ ξ₂ : ℝ → W} (d : ∀ n, HasDerivAt ξ (ξ₁ n) n) (d₁ : ∀ n, HasDerivAt ξ₁ (ξ₂ n) n) {τ M f g h : ℝ → ℝ} {τ' M' f' g' h' x : ℝ}
    (hτ : HasDerivAt τ τ' x) (hM : HasDerivAt M M' x) (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun x => f x • U (τ x) (ξ (M x)) + g x • (-(Complex.I • H)) (U (τ x) (ξ (M x))) + h x • U (τ x) (ξ₁ (M x)))
      (tale H U ξ ξ₁ (f x) (τ x) (M x) f' τ' M' + (-(Complex.I • H)) (tale H U ξ ξ₁ (g x) (τ x) (M x) g' τ' M') + tale H U ξ₁ ξ₂ (h x) (τ x) (M x) h' τ' M') x := by
  have m := ((-(Complex.I • H)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x (tale_is Ut d hg hτ hM)
  have e : ∀ x, (-(Complex.I • H)) (g x • U (τ x) (ξ (M x))) = g x • (-(Complex.I • H)) (U (τ x) (ξ (M x))) := fun x => (-(Complex.I • H)).map_smul_of_tower _ _
  refine ((tale_is Ut d hf hτ hM).add (m.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => (e x).symm))).add (tale_is Ut d₁ hh hτ hM)

theorem said_cont {X : Type*} [TopologicalSpace X] {S : Set X} {U : ℝ → W →L[ℂ] W} (Uc : Continuous U) {ξ : ℝ → W} (ξc : Continuous ξ) {τ M : X → ℝ} (hτ : ContinuousOn τ S) (hM : ContinuousOn M S) : ContinuousOn (fun x => U (τ x) (ξ (M x))) S :=
  (Uc.comp_continuousOn hτ).clm_apply (ξc.comp_continuousOn hM)

theorem tale_cont {X : Type*} [TopologicalSpace X] {S : Set X} (H : W →L[ℂ] W) {U : ℝ → W →L[ℂ] W} (Uc : Continuous U) {ξ ξ₁ : ℝ → W} (ξc : Continuous ξ) (ξc₁ : Continuous ξ₁) {f τ M f' τ' M' : X → ℝ}
    (hf : ContinuousOn f S) (hτ : ContinuousOn τ S) (hM : ContinuousOn M S) (hf' : ContinuousOn f' S) (hτ' : ContinuousOn τ' S) (hM' : ContinuousOn M' S) :
    ContinuousOn (fun x => tale H U ξ ξ₁ (f x) (τ x) (M x) (f' x) (τ' x) (M' x)) S :=
  ((hf'.smul (said_cont Uc ξc hτ hM)).add ((hf.mul hτ').smul ((ContinuousLinearMap.continuous _).comp_continuousOn (said_cont Uc ξc hτ hM)))).add ((hf.mul hM').smul (said_cont Uc ξc₁ hτ hM))

end story

section ride
variable {μ q r : ℝ}

/-- The continuity of all numbers that enter the story. -/
theorem all_cont (μ0 : 0 ≤ μ) (q0 : 0 < q) {S : Set (ℝ × ℝ)} (w : ∀ p ∈ S, Within μ r p.1 p.2) :
    (ContinuousOn (fun p : ℝ × ℝ => phase μ q r p.1 p.2) S ∧ ContinuousOn (fun p : ℝ × ℝ => phaseS μ q r p.1 p.2) S ∧ ContinuousOn (fun p : ℝ × ℝ => phaseC μ q r p.1 p.2) S ∧ ContinuousOn (fun p : ℝ × ℝ => phaseSC μ q r p.1 p.2) S) ∧
    (ContinuousOn (fun p : ℝ × ℝ => mass μ q r p.1 p.2) S ∧ ContinuousOn (fun p : ℝ × ℝ => massC μ q r p.1 p.2) S) ∧
    (ContinuousOn (fun p : ℝ × ℝ => since μ q r p.1 p.2) S ∧ ContinuousOn (fun p : ℝ × ℝ => sinceC μ q r p.1 p.2) S) ∧
    (ContinuousOn (fun p : ℝ × ℝ => thick μ q r p.1 p.2) S ∧ ContinuousOn (fun p : ℝ × ℝ => thickC μ q r p.1 p.2) S) := by
  have a := fun p hp => stretch_at (w p hp)
  have t := fun p hp => speed_at μ0 q0 (w p hp)
  have t0 := fun p hp => (speed_spec μ0 q0 (w p hp)).1
  have a0 := fun p hp => stretch_pos (w p hp)
  have b0 : ∀ p ∈ S, 0 < r - p.1 := fun p hp => sub_pos.2 (w p hp).1
  have g0 := fun p hp => pull'_pos μ0 q0 (t0 p hp).le
  have m : ∀ p ∈ S, ContDiffAt ℝ 1 (fun p : ℝ × ℝ => mass μ q r p.1 p.2) p := fun p hp => width_at.mul (contDiffAt_const.add ((t p hp).pow 2))
  refine ⟨⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩, ⟨fun p hp => ?_, fun p hp => ?_⟩, ⟨fun p hp => ?_, fun p hp => ?_⟩, fun p hp => ?_, fun p hp => ?_⟩
  · exact (width_at.mul (((a p hp).mul (t p hp)).sub (((a p hp).sub contDiffAt_const).div (t p hp) (t0 p hp).ne'))).continuousAt.continuousWithinAt
  · exact (((a p hp).sub contDiffAt_const).div (t p hp) (t0 p hp).ne').continuousAt.continuousWithinAt
  · exact ((t p hp).div (a p hp) (a0 p hp).ne').continuousAt.continuousWithinAt
  · exact (contDiffAt_const.div ((((contDiffAt_const.mul (a p hp)).mul width_at).mul (contDiffAt_const.add ((t p hp).pow 2))).mul (pull'_at (t p hp)))
      (mul_pos (mul_pos (mul_pos (mul_pos two_pos (a0 p hp)) (b0 p hp)) (one_sq _)) (g0 p hp)).ne').continuousAt.continuousWithinAt
  · exact (m p hp).continuousAt.continuousWithinAt
  · exact (massX_at (t p hp) (g0 p hp).ne' width_at contDiffAt_const (slopeC_at (w p hp))).continuousAt.continuousWithinAt
  · exact ((m p hp).mul (age_at (t p hp))).continuousAt.continuousWithinAt
  · exact (sinceX_at (t p hp) (g0 p hp).ne' width_at contDiffAt_const (slopeC_at (w p hp))).continuousAt.continuousWithinAt
  · exact (thick_at (t p hp) (g0 p hp)).continuousAt.continuousWithinAt
  · exact (thickX_at (t p hp) (g0 p hp) (slopeC_at (w p hp))).continuousAt.continuousWithinAt

/-- The three numbers in the slope of the story in `s` have one continuous derivative. -/
theorem all_smooth (μ0 : 0 ≤ μ) (q0 : 0 < q) {p : ℝ × ℝ} (w : Within μ r p.1 p.2) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => thickS μ q r p.1 p.2) p ∧ ContDiffAt ℝ 1 (fun p : ℝ × ℝ => thick μ q r p.1 p.2 * sinceS μ q r p.1 p.2) p ∧ ContDiffAt ℝ 1 (fun p : ℝ × ℝ => thick μ q r p.1 p.2 * massS μ q r p.1 p.2) p := by
  have t := speed_at μ0 q0 w
  have g0 := pull'_pos μ0 q0 (speed_spec μ0 q0 w).1.le
  have A := thick_at t g0
  exact ⟨thickX_at t g0 (slopeS_at w), A.mul (sinceX_at t g0.ne' width_at contDiffAt_const (slopeS_at w)), A.mul (massX_at t g0.ne' width_at contDiffAt_const (slopeS_at w))⟩

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Schrödinger's equation along the paths, at one point. -/
theorem law_at (μ0 : 0 ≤ μ) (q0 : 0 < q) {s c : ℝ} (w : Within μ r s c) (H : W →L[ℂ] W) (U : ℝ → W →L[ℂ] W) (ξ ξ₁ : ℝ → W) :
    phaseC μ q r s c • tale H U ξ ξ₁ (thick μ q r s c) (since μ q r s c) (mass μ q r s c) (thickS μ q r s c) (sinceS μ q r s c) (massS μ q r s c)
      + phaseS μ q r s c • tale H U ξ ξ₁ (thick μ q r s c) (since μ q r s c) (mass μ q r s c) (thickC μ q r s c) (sinceC μ q r s c) (massC μ q r s c)
      + phaseSC μ q r s c • thick μ q r s c • U (since μ q r s c) (ξ (mass μ q r s c))
      = -(Complex.I • (√((r - s) / c) • H) (thick μ q r s c • U (since μ q r s c) (ξ (mass μ q r s c)))) := by
  have m := mass_along μ0 q0 w
  have n := since_along μ0 q0 w
  have k := thick_along μ0 q0 w
  rw [root_eq]
  simp only [tale]
  generalize U (since μ q r s c) (ξ (mass μ q r s c)) = x
  generalize U (since μ q r s c) (ξ₁ (mass μ q r s c)) = y
  generalize thick μ q r s c = A at *
  have e : (-(Complex.I • ((stretch r s c)⁻¹ • H) (A • x))) = (A * (stretch r s c)⁻¹) • (-(Complex.I • H)) x := by
    have h : H (A • x) = A • H x := H.map_smul_of_tower A x
    simp only [smul_apply, neg_apply, h, smul_neg, smul_comm Complex.I, smul_smul, mul_comm]
  rw [e, ← n]
  generalize (-(Complex.I • H)) x = z
  have split : phaseC μ q r s c • (thickS μ q r s c • x + (A * sinceS μ q r s c) • z + (A * massS μ q r s c) • y) + phaseS μ q r s c • (thickC μ q r s c • x + (A * sinceC μ q r s c) • z + (A * massC μ q r s c) • y) + phaseSC μ q r s c • A • x
      = (phaseC μ q r s c * thickS μ q r s c + phaseS μ q r s c * thickC μ q r s c + phaseSC μ q r s c * A) • x + (A * (phaseC μ q r s c * sinceS μ q r s c + phaseS μ q r s c * sinceC μ q r s c)) • z + (A * (phaseC μ q r s c * massS μ q r s c + phaseS μ q r s c * massC μ q r s c)) • y := by
    module
  rw [split, k, m, mul_zero, zero_smul, zero_smul, zero_add, add_zero]

/-- **The exact path of a black hole that is filled with matter at rest.** The energy of the matter is `κ μ / a`. The energy of the body at the sizes `s` and `c` is `√(b / c) • H` with `b = r - s`. `phase` is an exact solution of the equation of relativity for the sizes of space. The body goes through the story `U τ (ξ M)`: `τ` is the proper time since the sphere had its largest size, `U` is Schrödinger's law with the energy `H`, and `M` is the mass of the black hole. `ξ` is any family of states that depends on the mass and has two continuous derivatives. Where `ξ` and its slope vanish, the slope of the story in `s` vanishes too. The last line says that the weight of the story, as a measure in `c`, is the weight of `ξ` as a measure over the masses. -/
theorem ride {T c₀ c₁ : ℝ} (μ0 : 0 ≤ μ) (q0 : 0 < q) (c0 : 0 < c₀) (Tr : T < r) (small : μ ^ 2 * r < c₀) {H : W →L[ℂ] W} {U : ℝ → W →L[ℂ] W} (Ut : ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t)
    {ξ ξ₁ ξ₂ : ℝ → W} (ξc : Continuous ξ₂) (d : ∀ n, HasDerivAt ξ (ξ₁ n) n) (d₁ : ∀ n, HasDerivAt ξ₁ (ξ₂ n) n) :
    ∃ (σsc : ℝ → ℝ → ℝ) (χs χc χsc : ℝ → ℝ → W),
      Heavyroad.Ride (fun s c => μ * √((r - s) / c)) (fun s c => √((r - s) / c) • H) T c₀ c₁ (phase μ q r) (phaseS μ q r) (phaseC μ q r) σsc
        (fun s c => thick μ q r s c • U (since μ q r s c) (ξ (mass μ q r s c))) χs χc χsc ∧
      (∀ s c, ξ (mass μ q r s c) = 0 → ξ₁ (mass μ q r s c) = 0 → χs s c = 0) ∧
      ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, HasDerivAt (fun c => mass μ q r s c) (phaseC μ q r s c * thick μ q r s c ^ 2) c ∧ 0 < phaseC μ q r s c := by
  have w : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, Within μ r s c := fun s hs c hc => within_of μ0 c0 Tr small hs hc.1
  have w' : ∀ p ∈ Icc 0 T ×ˢ Icc c₀ c₁, Within μ r p.1 p.2 := fun p hp => w p.1 hp.1 p.2 hp.2
  have i : ∀ {a b x : ℝ}, x ∈ Ioo a b → x ∈ Icc a b := fun h => Ioo_subset_Icc_self h
  obtain ⟨⟨k, ks, kc, ksc⟩, ⟨m, mc⟩, ⟨n, nc⟩, A, Ac⟩ := all_cont (q := q) μ0 q0 w'
  have Uc : Continuous U := continuous_iff_continuousAt.2 fun t => (Ut t).continuousAt
  have c1 : Continuous ξ := continuous_iff_continuousAt.2 fun t => (d t).continuousAt
  have c2 : Continuous ξ₁ := continuous_iff_continuousAt.2 fun t => (d₁ t).continuousAt
  have sm := fun p hp => all_smooth (q := q) μ0 q0 (w' p hp)
  have fs : ContinuousOn (fun p : ℝ × ℝ => thickS μ q r p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁) := fun p hp => (sm p hp).1.continuousAt.continuousWithinAt
  have gs : ContinuousOn (fun p : ℝ × ℝ => thick μ q r p.1 p.2 * sinceS μ q r p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁) := fun p hp => (sm p hp).2.1.continuousAt.continuousWithinAt
  have hs : ContinuousOn (fun p : ℝ × ℝ => thick μ q r p.1 p.2 * massS μ q r p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁) := fun p hp => (sm p hp).2.2.continuousAt.continuousWithinAt
  obtain ⟨f', fc, fd⟩ := slope_of (F := thickS μ q r) fun p hp => (sm p hp).1
  obtain ⟨g', gc, gd⟩ := slope_of (F := fun s c => thick μ q r s c * sinceS μ q r s c) fun p hp => (sm p hp).2.1
  obtain ⟨h', hc, hd⟩ := slope_of (F := fun s c => thick μ q r s c * massS μ q r s c) fun p hp => (sm p hp).2.2
  refine ⟨phaseSC μ q r,
    fun s c => tale H U ξ ξ₁ (thick μ q r s c) (since μ q r s c) (mass μ q r s c) (thickS μ q r s c) (sinceS μ q r s c) (massS μ q r s c),
    fun s c => tale H U ξ ξ₁ (thick μ q r s c) (since μ q r s c) (mass μ q r s c) (thickC μ q r s c) (sinceC μ q r s c) (massC μ q r s c),
    fun s c => tale H U ξ ξ₁ (thickS μ q r s c) (since μ q r s c) (mass μ q r s c) (f' s c) (sinceC μ q r s c) (massC μ q r s c)
      + (-(Complex.I • H)) (tale H U ξ ξ₁ (thick μ q r s c * sinceS μ q r s c) (since μ q r s c) (mass μ q r s c) (g' s c) (sinceC μ q r s c) (massC μ q r s c))
      + tale H U ξ₁ ξ₂ (thick μ q r s c * massS μ q r s c) (since μ q r s c) (mass μ q r s c) (h' s c) (sinceC μ q r s c) (massC μ q r s c),
    ⟨k, ks, kc, ksc, A.smul (said_cont Uc c1 n m), ?_, tale_cont H Uc c1 c2 A n m Ac nc mc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun s c x0 x1 => ?_, fun s hs c hc => ⟨?_, ?_⟩⟩
  · have u := said_cont Uc c1 n m
    exact ((fs.smul u).add (gs.smul ((ContinuousLinearMap.continuous _).comp_continuousOn u))).add (hs.smul (said_cont Uc c2 n m))
  · exact ((tale_cont H Uc c1 c2 fs n m fc nc mc).add ((ContinuousLinearMap.continuous _).comp_continuousOn (tale_cont H Uc c1 c2 gs n m gc nc mc))).add (tale_cont H Uc c2 ξc hs n m hc nc mc)
  · exact fun s hs c hc => phase_s μ0 q0 (w s (i hs) c (i hc))
  · exact fun s hs c hc => phase_c μ0 q0 (w s hs c (i hc))
  · exact fun s hs c hc => phase_sc μ0 q0 (w s (i hs) c (i hc))
  · exact fun s hs c hc => have v := w s (i hs) c (i hc); tale_is Ut d (thick_s μ0 q0 v) (since_s μ0 q0 v) (mass_s μ0 q0 v)
  · exact fun s hs c hc => have v := w s hs c (i hc); tale_is Ut d (thick_c μ0 q0 v) (since_c μ0 q0 v) (mass_c μ0 q0 v)
  · exact fun s hs c hc => have v := w s (i hs) c (i hc)
      tale_twice Ut d d₁ (since_c μ0 q0 v) (mass_c μ0 q0 v) (fd s c ⟨i hs, i hc⟩) (gd s c ⟨i hs, i hc⟩) (hd s c ⟨i hs, i hc⟩)
  · exact fun s hs c hc => phase_road μ0 q0 (w s (i hs) c (i hc))
  · exact fun s hs c hc => law_at μ0 q0 (w s (i hs) c (i hc)) H U ξ ξ₁
  · simp only [tale, x0, x1, map_zero, smul_zero, add_zero]
  · exact (mass_c μ0 q0 (w s hs c hc)).congr_deriv (massC_eq μ0 q0 (w s hs c hc))
  · exact div_pos (speed_spec μ0 q0 (w s hs c hc)).1 (stretch_pos (w s hs c hc))

/-- **The mass grows with `c`.** At each size of the sphere, different values of `c` belong to different masses. -/
theorem mass_moves {T c₀ c₁ : ℝ} (μ0 : 0 ≤ μ) (q0 : 0 < q) (c0 : 0 < c₀) (Tr : T < r) (small : μ ^ 2 * r < c₀) {s : ℝ} (hs : s ∈ Icc 0 T) : StrictMonoOn (mass μ q r s) (Icc c₀ c₁) := by
  have w : ∀ c ∈ Icc c₀ c₁, Within μ r s c := fun c hc => within_of μ0 c0 Tr small hs hc.1
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun c hc => (mass_c μ0 q0 (w c hc)).continuousAt.continuousWithinAt) fun c hc => ?_
  have v := w c (interior_subset hc)
  have t0 := (speed_spec μ0 q0 v).1
  rw [(mass_c μ0 q0 v).deriv, massC_eq μ0 q0 v]
  exact mul_pos (div_pos t0 (stretch_pos v)) (pow_pos (inv_pos.2 (Real.sqrt_pos.2 (pull'_pos μ0 q0 t0.le))) 2)

end ride

section known

/-- The size of the sphere in a black hole of mass `M`, at the speed `t`. -/
noncomputable def sphere (M t : ℝ) : ℝ := M / (1 + t ^ 2)

/-- The slope of the proper time `M * age t` in the parameter `t`. -/
noncomputable def beat (M t : ℝ) : ℝ := 2 * M / (1 + t ^ 2) ^ 2

/-- The rate at which the stretch of the tube grows in proper time. -/
noncomputable def growth (μ q M t : ℝ) : ℝ := pull' μ q t * (1 + t ^ 2) ^ 2 / (2 * M)

/-- **The path is the one of relativity.** The parameter is the speed `t > 0`. The sphere has the size `b = sphere M t`, the tube has the stretch `a = pull μ q t`, and the proper time is `τ = M * age t`. The first three lines give the slopes: `dτ/dt = beat`, `db/dτ = -t` and `da/dτ = growth`. The next two lines are the equations of Einstein for an evenly filled inside with matter at rest: `b * (1 + (db/dτ) ^ 2)` keeps the value `M`, because there is no pressure along the tube, and the density of the matter belongs to the energy `μ`. The last line gives the speed from the size of the sphere. -/
theorem known (μ q : ℝ) {M t : ℝ} (M0 : 0 < M) (t0 : 0 < t) :
    HasDerivAt (fun t => M * age t) (beat M t) t ∧
    HasDerivAt (sphere M) (-t * beat M t) t ∧
    HasDerivAt (pull μ q) (growth μ q M t * beat M t) t ∧
    sphere M t * (1 + (-t) ^ 2) = M ∧
    2 * sphere M t * growth μ q M t * (-t) + pull μ q t * (1 + (-t) ^ 2) = μ ∧
    t = √(M / sphere M t - 1) := by
  have n := (one_sq t).ne'
  refine ⟨((age_slope t).const_mul M).congr_deriv ?_, ?_, (pull_slope μ q t).congr_deriv ?_, ?_, ?_, ?_⟩
  · rw [beat]; ring
  · refine ((hasDerivAt_const t M).div (((hasDerivAt_id t).pow 2).const_add 1) n).congr_deriv ?_
    simp only [beat, id, Pi.pow_apply]
    field_simp
    push_cast
    ring
  · rw [growth, beat]; field_simp
  · rw [sphere]; field_simp
  · have e := pull_eq μ q t
    have h : 2 * sphere M t * growth μ q M t * (-t) = -(t * pull' μ q t * (1 + t ^ 2)) := by
      rw [sphere, growth]; field_simp
    rw [h, neg_sq]
    linarith
  · have h : M / sphere M t - 1 = t ^ 2 := by rw [sphere]; field_simp; ring
    rw [h, Real.sqrt_sq t0.le]

/-- The functions of `ride`, read along the path of `known`. There the stretch is `a`, the speed is `t`, the mass is `M` and the proper time is `M * age t`. The sizes `s` and `c` change in proper time at the rates `a * phaseC` and `a * phaseS`, so the path of relativity is a path that belongs to the phase. -/
theorem on_path {μ q M t : ℝ} (r : ℝ) (μ0 : 0 ≤ μ) (q0 : 0 < q) (M0 : 0 < M) (t0 : 0 < t) :
    let s := fun t => r - sphere M t
    let c := fun t => pull μ q t ^ 2 * sphere M t
    stretch r (s t) (c t) = pull μ q t ∧ speed μ q r (s t) (c t) = t ∧ mass μ q r (s t) (c t) = M ∧ since μ q r (s t) (c t) = M * age t ∧
    HasDerivAt s (pull μ q t * phaseC μ q r (s t) (c t) * beat M t) t ∧ HasDerivAt c (pull μ q t * phaseS μ q r (s t) (c t) * beat M t) t := by
  intro s c
  have b0 : 0 < sphere M t := div_pos M0 (one_sq t)
  have f := fall_pull μ0 q0 t0
  have a0 : 0 < pull μ q t := μ0.trans_lt f.1
  have sb : r - s t = sphere M t := sub_sub_cancel _ _
  have e1 : stretch r (s t) (c t) = pull μ q t := by
    rw [stretch, sb, mul_div_assoc, div_self b0.ne', mul_one, Real.sqrt_sq a0.le]
  have e2 : speed μ q r (s t) (c t) = t := by rw [speed, e1, f.2]
  obtain ⟨-, kb, ka, k1, k2, -⟩ := known μ q M0 t0
  have e3 : mass μ q r (s t) (c t) = M := by rw [mass, e2, sb, ← neg_sq t, k1]
  refine ⟨e1, e2, e3, by rw [since, e3, e2], (kb.const_sub r).congr_deriv ?_, ((ka.pow 2).mul kb).congr_deriv ?_⟩
  · rw [phaseC, e1, e2]
    field_simp
  · rw [phaseS, e1, e2]
    have h : pull μ q t - μ = t * (2 * sphere M t * growth μ q M t - pull μ q t * t) := by linarith
    rw [h, mul_div_cancel_left₀ _ t0.ne']
    simp only [Pi.pow_apply]
    push_cast
    ring

end known

#print axioms one_sq
#print axioms age_slope
#print axioms age_zero
#print axioms age_nonneg
#print axioms pull_slope
#print axioms pull_eq
#print axioms pull'_pos
#print axioms pull_mono
#print axioms pull_zero
#print axioms fall_is
#print axioms fall_spec
#print axioms fall_pull
#print axioms age_smooth
#print axioms fall_smooth
#print axioms within_of
#print axioms speed_spec
#print axioms stretch_sq
#print axioms stretch_pos
#print axioms root_eq
#print axioms stretch_c
#print axioms stretch_s
#print axioms speed_c
#print axioms speed_s
#print axioms mass_x
#print axioms since_x
#print axioms thick_x
#print axioms energy_eq
#print axioms phase_s
#print axioms phase_c
#print axioms phase_sc
#print axioms phase_road
#print axioms mass_s
#print axioms mass_c
#print axioms since_s
#print axioms since_c
#print axioms thick_s
#print axioms thick_c
#print axioms mass_along
#print axioms since_along
#print axioms thick_along
#print axioms massC_eq
#print axioms slope_of
#print axioms age_at
#print axioms pull'_at
#print axioms massX_at
#print axioms sinceX_at
#print axioms thick_at
#print axioms thickX_at
#print axioms width_at
#print axioms stretch_at
#print axioms speed_at
#print axioms slopeS_at
#print axioms slopeC_at
#print axioms life_is
#print axioms moves
#print axioms life_keeps
#print axioms tale_is
#print axioms tale_twice
#print axioms said_cont
#print axioms tale_cont
#print axioms all_cont
#print axioms all_smooth
#print axioms law_at
#print axioms ride
#print axioms mass_moves
#print axioms known
#print axioms on_path
end Dustroad
