import Escapes
import Tracks
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/- Free flight, and what follows from it. A universe has finitely many quantities `x i`. Its energy operator is a sum of squares of their momenta, each with a factor `c i` of either sign, and anything else. If there are directions in which everything else fades away, some state of the universe never comes back. -/
namespace Flight
open Kasner MeasureTheory Filter Metric Typical Bare Beats
open scoped Topology InnerProductSpace ComplexConjugate ContDiff

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- One step in the quantity `x i`. -/
def dir (i : I) : I → ℝ := Pi.single i 1

/-- How fast `f` changes with the quantity `x i`. -/
noncomputable def slope (i : I) (f : (I → ℝ) → ℂ) (x : I → ℝ) : ℂ := deriv (fun s : ℝ => f (x + s • dir i)) 0

/-- The squares of the momenta, each with its factor: `-∑ c i ∂ᵢ∂ᵢ f`. -/
noncomputable def kin (c : I → ℝ) (f : (I → ℝ) → ℂ) (x : I → ℝ) : ℂ := -∑ i, (c i : ℂ) * slope i (slope i f) x

omit [Fintype I] in
theorem slope_of {i : I} {f : (I → ℝ) → ℂ} {z : ℂ} {x : I → ℝ} (h : HasDerivAt (fun s : ℝ => f (x + s • dir i)) z 0) : slope i f x = z := h.deriv

theorem slope_has {f : (I → ℝ) → ℂ} (h : Differentiable ℝ f) (i : I) (x : I → ℝ) : HasDerivAt (fun s : ℝ => f (x + s • dir i)) (fderiv ℝ f x (dir i)) 0 := by
  have a : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • dir i) := by rw [zero_smul, add_zero]; exact (h x).hasFDerivAt
  have l : HasDerivAt (fun s : ℝ => x + s • dir i) (dir i) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dir i)).const_add x
  exact a.comp_hasDerivAt 0 l

theorem slope_at {f : (I → ℝ) → ℂ} (h : Differentiable ℝ f) (i : I) (x : I → ℝ) : slope i f x = fderiv ℝ f x (dir i) := slope_of (slope_has h i x)

theorem slope_smooth {f : (I → ℝ) → ℂ} {m : WithTop ℕ∞} (h : ContDiff ℝ (m + 1) f) (i : I) : ContDiff ℝ m (slope i f) := by
  rw [show slope i f = fun x => fderiv ℝ f x (dir i) from funext (slope_at (h.differentiable (by simp)) i)]
  exact (h.fderiv_right le_rfl).clm_apply contDiff_const

theorem slope_out {f : (I → ℝ) → ℂ} (h : ContDiff ℝ 1 f) (s : HasCompactSupport f) (i : I) : HasCompactSupport (slope i f) := by
  rw [show slope i f = fun x => fderiv ℝ f x (dir i) from funext (slope_at (h.differentiable (by simp)) i)]
  exact s.fderiv_apply ℝ _

/-- The squares of the momenta make a state out of a smooth state. -/
noncomputable def moved (c : I → ℝ) (f : State (volume : Measure (I → ℝ))) (h : ContDiff ℝ 2 f) : State (volume : Measure (I → ℝ)) :=
  ⟨kin c f, by
    have : ∀ i, Continuous (slope i (slope i f)) := fun i => (slope_smooth (m := 0) (slope_smooth (m := 1) h i) i).continuous
    unfold kin; fun_prop, by
    have : HasCompactSupport (fun x => ∑ i, (c i : ℂ) * slope i (slope i f) x) := by
      have e : (fun x => ∑ i, (c i : ℂ) * slope i (slope i f) x) = ∑ i, fun x => (c i : ℂ) * slope i (slope i f) x := by ext x; simp
      rw [e]
      exact Finset.sum_induction _ HasCompactSupport (fun _ _ => HasCompactSupport.add) HasCompactSupport.zero fun i _ => (slope_out (slope_smooth (m := 1) h i) (slope_out (h.of_le one_le_two) f.2.2 i) i).mul_left
    exact this.neg⟩

/-- The phase of free flight is `-act c x / t`. -/
noncomputable def act (c x : I → ℝ) : ℝ := ∑ i, x i ^ 2 / (4 * c i)

omit [DecidableEq I] in
theorem act_cont (c : I → ℝ) : Continuous (act c) := by unfold act; fun_prop

/-- The size of the state that flies. -/
noncomputable def size (I : Type*) [Fintype I] (t : ℝ) : ℝ := Real.exp (-(Fintype.card I : ℝ) / 2 * Real.log t)

/-- Free flight from one place: at the time `t` the state `f` is `t` times as wide. -/
noncomputable def wave (c : I → ℝ) (f : (I → ℝ) → ℂ) (t : ℝ) (x : I → ℝ) : ℂ := size I t * (f (t⁻¹ • x) * phase (-(act c x / t)))

noncomputable def spread (c : I → ℝ) (f : State (volume : Measure (I → ℝ))) (t : ℝ) : State (volume : Measure (I → ℝ)) :=
  if h : 0 < t then ⟨wave c f t, continuous_const.mul ((f.2.1.comp (continuous_const_smul _)).mul (phase_cont.comp ((act_cont c).div_const t).neg)),
    ((f.2.2.comp_homeomorph (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero h.ne'))).mul_right).mul_left⟩ else 0

omit [DecidableEq I] in
theorem spread_at (c : I → ℝ) (f : State (volume : Measure (I → ℝ))) {t : ℝ} (h : 0 < t) (x : I → ℝ) : spread c f t x = wave c f t x := by unfold spread; rw [dif_pos h]

omit [DecidableEq I] in
/-- The flight keeps the length. -/
theorem spread_norm (c : I → ℝ) (f : State (volume : Measure (I → ℝ))) {t : ℝ} (h : 0 < t) : ‖spread c f t‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Kasner.sq, Kasner.sq]
  have e : ∀ x, ‖spread c f t x‖ ^ 2 = size I t ^ 2 * ‖f (t⁻¹ • x)‖ ^ 2 := fun x => by
    rw [spread_at c f h]; unfold wave
    rw [norm_mul, norm_mul, phase_norm, mul_one, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [e]
  have m : ∫ x, ‖f (t⁻¹ • x)‖ ^ 2 = t ^ Fintype.card I * ∫ x, ‖f x‖ ^ 2 := by
    have e := (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero h.ne')).isClosedEmbedding.measurableEmbedding.integral_map (μ := (volume : Measure (I → ℝ))) (fun x => ‖f x‖ ^ 2)
    have e' := Measure.map_addHaar_smul (volume : Measure (I → ℝ)) (inv_ne_zero h.ne')
    rw [show (⇑(Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero h.ne')) : (I → ℝ) → I → ℝ) = (t⁻¹ • ·) from rfl, e', integral_smul_measure] at e
    rw [← e, Module.finrank_fintype_fun_eq_card, ENNReal.toReal_ofReal (abs_nonneg _), inv_pow, inv_inv, abs_of_pos (by positivity), smul_eq_mul]
  rw [integral_const_mul, m, ← mul_assoc]
  have : size I t ^ 2 * t ^ Fintype.card I = 1 := by
    unfold size
    rw [← Real.exp_nat_mul, ← Real.exp_log (pow_pos h (Fintype.card I)), ← Real.exp_add, Real.log_pow]
    rw [Real.exp_eq_one_iff]; push_cast; ring
  rw [this, one_mul]

omit [Fintype I] in
theorem phase_line {g : ℝ → ℝ} {g' s : ℝ} (h : HasDerivAt g g' s) : HasDerivAt (fun s => phase (g s)) (phase (g s) * (-Complex.I * g')) s := by
  unfold phase
  exact (h.ofReal_comp.const_mul (-Complex.I)).cexp

/-- The slope of the flying state. -/
theorem wave_slope {c : I → ℝ} (c0 : ∀ i, c i ≠ 0) {f : (I → ℝ) → ℂ} (h : ContDiff ℝ 1 f) {t : ℝ} (t0 : 0 < t) (i : I) (x : I → ℝ) :
    HasDerivAt (fun s : ℝ => wave c f t (x + s • dir i)) (size I t * ((t : ℂ)⁻¹ * slope i f (t⁻¹ • x) + Complex.I * x i / (2 * c i * t) * f (t⁻¹ • x)) * phase (-(act c x / t))) 0 := by
  have a : HasDerivAt (fun s : ℝ => f (t⁻¹ • (x + s • dir i))) ((t : ℂ)⁻¹ * slope i f (t⁻¹ • x)) 0 := by
    have d : HasDerivAt (fun s : ℝ => f (t⁻¹ • x + s • dir i)) (slope i f (t⁻¹ • x)) (t⁻¹ * 0) := by
      rw [mul_zero, slope_at (h.differentiable (by simp))]; exact slope_has (h.differentiable (by simp)) _ _
    have l : HasDerivAt (fun s : ℝ => t⁻¹ * s) t⁻¹ 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul t⁻¹
    have := d.scomp (0 : ℝ) l
    rw [Complex.real_smul, Complex.ofReal_inv] at this
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    show f _ = f _
    rw [smul_add, smul_smul]
  have b : HasDerivAt (fun s : ℝ => -(act c (x + s • dir i) / t)) (-(x i / (2 * c i * t))) 0 := by
    have e : ∀ s : ℝ, act c (x + s • dir i) = act c x + (2 * x i * s + s ^ 2) / (4 * c i) := fun s => by
      unfold act
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ (fun i => x i ^ 2 / (4 * c i)) (Finset.mem_univ i)]
      rw [Finset.sum_congr rfl (g := fun k => x k ^ 2 / (4 * c k)) fun k hk => by simp [dir, Finset.ne_of_mem_erase hk]]
      simp only [dir, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]; ring
    simp only [e]
    have : HasDerivAt (fun s : ℝ => 2 * x i * s + s ^ 2) (2 * x i) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * x i)).add (hasDerivAt_pow 2 (0 : ℝ))
    convert (((this.div_const (4 * c i)).const_add (act c x)).div_const t).neg using 1
    have := c0 i; field_simp; ring
  have := (a.mul (phase_line b)).const_mul (size I t : ℂ)
  refine this.congr_deriv ?_
  simp only [zero_smul, add_zero]
  push_cast; ring

/-- The squares of the momenta of the flying state. -/
theorem wave_kin {c : I → ℝ} (c0 : ∀ i, c i ≠ 0) {f : (I → ℝ) → ℂ} (h : ContDiff ℝ 2 f) {t : ℝ} (t0 : 0 < t) (x : I → ℝ) :
    kin c (wave c f t) x = size I t * phase (-(act c x / t)) * ((t : ℂ)⁻¹ ^ 2 * kin c f (t⁻¹ • x) - Complex.I * (t : ℂ)⁻¹ ^ 2 * (∑ i, x i * slope i f (t⁻¹ • x)) + (-Complex.I * Fintype.card I / (2 * t) + act c x / t ^ 2) * f (t⁻¹ • x)) := by
  have two : ∀ i, slope i (slope i (wave c f t)) x = size I t * phase (-(act c x / t)) * ((t : ℂ)⁻¹ ^ 2 * slope i (slope i f) (t⁻¹ • x) + (t : ℂ)⁻¹ * (Complex.I * x i / (c i * t)) * slope i f (t⁻¹ • x) + (Complex.I / (2 * c i * t) + (Complex.I * x i / (2 * c i * t)) ^ 2) * f (t⁻¹ • x)) := fun i => by
    have e : slope i (wave c f t) = fun x => (t : ℂ)⁻¹ * wave c (slope i f) t x + (Complex.I / (2 * c i * t)) * (x i * wave c f t x) := funext fun y => by
      rw [slope_of (wave_slope c0 (h.of_le one_le_two) t0 i y)]; unfold wave; ring
    rw [e]
    have co : HasDerivAt (fun s : ℝ => (((x + s • dir i : I → ℝ) i : ℝ) : ℂ)) 1 0 := by
      have : HasDerivAt (fun s : ℝ => (x + s • dir i : I → ℝ) i) 1 0 := by simpa [dir] using (hasDerivAt_id (0 : ℝ)).const_add (x i)
      simpa using this.ofReal_comp
    refine slope_of (((wave_slope c0 (slope_smooth (m := 1) h i) t0 i x).const_mul (t : ℂ)⁻¹).add ((co.mul (wave_slope c0 (h.of_le one_le_two) t0 i x)).const_mul (Complex.I / (2 * c i * t))) |>.congr_deriv ?_)
    simp only [zero_smul, add_zero]; unfold wave; ring
  unfold kin
  simp only [two]
  have tc : (t : ℂ) ≠ 0 := by exact_mod_cast t0.ne'
  have cc : ∀ i, (c i : ℂ) ≠ 0 := fun i => by exact_mod_cast c0 i
  have a : (act c x : ℂ) = ∑ i, (x i : ℂ) ^ 2 / (4 * c i) := by unfold act; push_cast; rfl
  have n : (Fintype.card I : ℂ) = ∑ _i : I, (1 : ℂ) := by simp
  rw [a, n, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := cc i
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp
  ring_nf
  rw [I2]; ring

/-- How fast the flying state changes. -/
noncomputable def rate (c : I → ℝ) (f : (I → ℝ) → ℂ) (t : ℝ) (x : I → ℝ) : ℂ :=
  size I t * phase (-(act c x / t)) * ((-(Fintype.card I / (2 * t)) - Complex.I * (act c x / t ^ 2)) * f (t⁻¹ • x) - (t : ℂ)⁻¹ ^ 2 * ∑ i, x i * slope i f (t⁻¹ • x))

theorem wave_rate (c : I → ℝ) {f : (I → ℝ) → ℂ} (h : ContDiff ℝ 1 f) {t : ℝ} (t0 : 0 < t) (x : I → ℝ) : HasDerivAt (fun t => wave c f t x) (rate c f t x) t := by
  have a : HasDerivAt (size I) (size I t * (-(Fintype.card I / (2 * t)))) t := by
    refine (((Real.hasDerivAt_log t0.ne').const_mul (-(Fintype.card I : ℝ) / 2)).exp).congr_deriv ?_
    unfold size; field_simp
  have i : HasDerivAt (fun t : ℝ => t⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv t0.ne'
  have b : HasDerivAt (fun t : ℝ => f (t⁻¹ • x)) (-(t : ℂ)⁻¹ ^ 2 * ∑ i, x i * slope i f (t⁻¹ • x)) t := by
    have := ((h.differentiable le_rfl) (t⁻¹ • x)).hasFDerivAt.comp_hasDerivAt t (i.smul_const x)
    refine this.congr_deriv ?_
    have e : x = ∑ i, x i • dir i := by conv_lhs => rw [pi_eq_sum_univ' x]
                                        rfl
    rw [map_smul]
    conv_lhs => rw [show fderiv ℝ f (t⁻¹ • x) x = fderiv ℝ f (t⁻¹ • x) (∑ i, x i • dir i) from congrArg _ e]
    rw [map_sum, Complex.real_smul]
    simp only [map_smul, slope_at (h.differentiable le_rfl), Complex.real_smul]
    push_cast; ring
  have p : HasDerivAt (fun t : ℝ => phase (-(act c x / t))) (phase (-(act c x / t)) * (-Complex.I * ((act c x / t ^ 2 : ℝ) : ℂ))) t := by
    refine phase_line ?_
    refine (((i.const_mul (act c x)).neg).congr_deriv ?_)
    field_simp
  refine (a.ofReal_comp.mul (b.mul p)).congr_deriv ?_
  unfold rate; simp only [Pi.mul_apply]; push_cast; ring

/-- **The error of free flight** is as small as `1 / t ^ 2`. -/
theorem wave_error {c : I → ℝ} (c0 : ∀ i, c i ≠ 0) {f : (I → ℝ) → ℂ} (h : ContDiff ℝ 2 f) {t : ℝ} (t0 : 0 < t) (x : I → ℝ) :
    rate c f t x + Complex.I * kin c (wave c f t) x = Complex.I * (t : ℂ)⁻¹ ^ 2 * wave c (kin c f) t x := by
  have tc : (t : ℂ) ≠ 0 := by exact_mod_cast t0.ne'
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [wave_kin c0 h t0]
  unfold rate wave
  field_simp
  ring_nf
  rw [I2]; ring

theorem rate_cont (c : I → ℝ) {f : (I → ℝ) → ℂ} (h : ContDiff ℝ 1 f) : ContinuousOn (fun q : ℝ × (I → ℝ) => rate c f q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have n : ∀ q ∈ (Set.Ioi 0 ×ˢ Set.univ : Set (ℝ × (I → ℝ))), q.1 ≠ 0 := fun q hq => (Set.mem_Ioi.mp hq.1).ne'
  have i : ContinuousOn (fun q : ℝ × (I → ℝ) => q.1⁻¹) (Set.Ioi 0 ×ˢ Set.univ) := continuousOn_fst.inv₀ n
  have y : ContinuousOn (fun q : ℝ × (I → ℝ) => q.1⁻¹ • q.2) (Set.Ioi 0 ×ˢ Set.univ) := i.smul continuousOn_snd
  have l : ContinuousOn (fun q : ℝ × (I → ℝ) => Real.log q.1) (Set.Ioi 0 ×ˢ Set.univ) := continuousOn_fst.log n
  have a : ContinuousOn (fun q : ℝ × (I → ℝ) => act c q.2) (Set.Ioi 0 ×ˢ Set.univ) := ((act_cont c).comp continuous_snd).continuousOn
  have f₁ := h.continuous.comp_continuousOn y
  have f₂ := fun i => (slope_smooth (m := 0) h i).continuous.comp_continuousOn y
  have s : ContinuousOn (fun q : ℝ × (I → ℝ) => (size I q.1 : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul l))
  have p : ContinuousOn (fun q : ℝ × (I → ℝ) => phase (-(act c q.2 / q.1))) (Set.Ioi 0 ×ˢ Set.univ) := phase_cont.comp_continuousOn (a.div continuousOn_fst n).neg
  have ic : ContinuousOn (fun q : ℝ × (I → ℝ) => (q.1 : ℂ)⁻¹) (Set.Ioi 0 ×ˢ Set.univ) := (Complex.continuous_ofReal.comp_continuousOn continuousOn_fst).inv₀ fun q hq => Complex.ofReal_ne_zero.mpr (n q hq)
  have ac : ContinuousOn (fun q : ℝ × (I → ℝ) => (act c q.2 : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := Complex.continuous_ofReal.comp_continuousOn a
  have co : ∀ i, ContinuousOn (fun q : ℝ × (I → ℝ) => ((q.2 i : ℝ) : ℂ)) (Set.Ioi 0 ×ˢ Set.univ) := fun i => (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)).continuousOn
  have sm : ContinuousOn (fun q : ℝ × (I → ℝ) => ∑ i, (q.2 i : ℂ) * slope i f (q.1⁻¹ • q.2)) (Set.Ioi 0 ×ˢ Set.univ) := continuousOn_finset_sum _ fun i _ => (co i).mul (f₂ i)
  refine ((s.mul p).mul ((((continuousOn_const (c := (Fintype.card I : ℂ) / 2)).mul ic).neg.sub ((continuousOn_const (c := Complex.I)).mul (ac.mul (ic.pow 2)))).mul f₁ |>.sub ((ic.pow 2).mul sm))).congr fun q hq => ?_
  have tc : (q.1 : ℂ) ≠ 0 := by exact_mod_cast n q hq
  show rate c f q.1 q.2 = size I q.1 * phase (-(act c q.2 / q.1)) * ((-((Fintype.card I : ℂ) / 2 * (q.1 : ℂ)⁻¹) - Complex.I * (act c q.2 * (q.1 : ℂ)⁻¹ ^ 2)) * f (q.1⁻¹ • q.2) - (q.1 : ℂ)⁻¹ ^ 2 * ∑ i, (q.2 i : ℂ) * slope i f (q.1⁻¹ • q.2))
  unfold rate
  congr 4
  · congr 1; field_simp
  · congr 1; field_simp

omit [DecidableEq I] in
theorem act_smooth (c : I → ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m (act c) := by
  unfold act
  exact ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).pow 2).div_const _

theorem phase_smooth {m : WithTop ℕ∞} : ContDiff ℝ m phase := by
  unfold phase
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

omit [DecidableEq I] in
/-- The flying state stays smooth. -/
theorem spread_smooth (c : I → ℝ) {f : State (volume : Measure (I → ℝ))} (h : ContDiff ℝ 2 f) (t : ℝ) : ContDiff ℝ 2 (spread c f t) := by
  by_cases t0 : 0 < t
  · rw [show (spread c f t : (I → ℝ) → ℂ) = wave c f t from funext (spread_at c f t0)]
    exact contDiff_const.mul ((h.comp (contDiff_const_smul _)).mul (phase_smooth.comp ((act_smooth c).div_const t).neg))
  · rw [show spread c f t = 0 by unfold spread; rw [dif_neg t0]]
    exact contDiff_const

#print axioms wave_kin
#print axioms wave_rate
#print axioms wave_error
end Flight
