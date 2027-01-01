import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Integral

/- A bell curve can be integrated over the whole line. An integral of a smooth function that lies below a bell curve does not change when the line of integration is moved up by one. -/
namespace Window
open MeasureTheory Filter Topology Set

/-- A bell curve around the instant `c`. The larger `b`, the narrower it is. -/
noncomputable def bell (b c x : ℝ) : ℝ := Real.exp (-(b * (x - c) ^ 2))

theorem bell_pos (b c x : ℝ) : 0 < bell b c x := Real.exp_pos _

theorem bell_continuous (b c : ℝ) : Continuous (bell b c) := by unfold bell; fun_prop

theorem bell_zero_integrable {b : ℝ} (hb : 0 < b) : Integrable (bell b 0) := by
  let f : C(ℝ, ℝ) := ⟨bell b 0, bell_continuous b 0⟩
  let r := Real.exp (-b)
  have r0 : 0 < r := Real.exp_pos _
  have r1 : r < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  let K : ℕ × Bool → TopologicalSpace.Compacts ℝ := fun p => if p.2 then ⟨Icc (p.1 : ℝ) (p.1 + 1), isCompact_Icc⟩ else ⟨Icc (-(p.1 + 1) : ℝ) (-p.1), isCompact_Icc⟩
  have cover : ⋃ i, (K i : Set ℝ) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
    have fl := Nat.floor_le (abs_nonneg x)
    have up := (Nat.lt_floor_add_one |x|).le
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h] at fl up
      exact ⟨(⌊x⌋₊, true), fl, up⟩
    · rw [abs_of_nonpos h] at fl up
      exact ⟨(⌊-x⌋₊, false), by show -((⌊-x⌋₊ : ℝ) + 1) ≤ x; linarith, by show x ≤ -(⌊-x⌋₊ : ℝ); linarith⟩
  have far : ∀ i, ∀ x ∈ (K i : Set ℝ), (i.1 : ℝ) ≤ |x| := by
    rintro ⟨n, d⟩ x hx
    cases d
    · obtain ⟨-, h⟩ := (hx : x ∈ Icc (-(n + 1) : ℝ) (-n))
      exact le_trans (by linarith) (neg_le_abs x)
    · obtain ⟨h, -⟩ := (hx : x ∈ Icc (n : ℝ) (n + 1))
      exact h.trans (le_abs_self x)
  have size : ∀ i, volume.real (K i : Set ℝ) = 1 := by
    rintro ⟨n, d⟩
    cases d
    · show volume.real (Icc (-(n + 1) : ℝ) (-n)) = 1
      rw [measureReal_def, Real.volume_Icc]
      simp
    · show volume.real (Icc (n : ℝ) (n + 1)) = 1
      rw [measureReal_def, Real.volume_Icc]
      simp
  have small : ∀ i, ‖f.restrict (K i)‖ ≤ r ^ i.1 := fun i => by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
    have h := far i x.1 x.2
    show ‖bell b 0 x.1‖ ≤ _
    rw [Real.norm_of_nonneg (bell_pos _ _ _).le, bell, ← Real.exp_nat_mul, sub_zero]
    refine Real.exp_le_exp.mpr ?_
    have n0 : (i.1 : ℝ) ≤ (i.1 : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos i.1 with e | e
      · rw [e]; norm_num
      · have : (1 : ℝ) ≤ i.1 := by exact_mod_cast e
        nlinarith
    have s : (i.1 : ℝ) ^ 2 ≤ x.1 ^ 2 := by
      rw [← sq_abs x.1]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    nlinarith
  have sum : Summable fun i : ℕ × Bool => r ^ i.1 := by
    have g := summable_geometric_of_lt_one r0.le r1
    refine (Summable.mul_of_nonneg g (Summable.of_finite (f := fun _ : Bool => (1 : ℝ))) (fun _ => by positivity) (fun _ => by positivity)).congr fun i => by simp
  refine integrable_of_summable_norm_restrict (f := f) (s := K) (Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) sum) cover
  rw [size, mul_one]
  exact small i

theorem bell_integrable {b : ℝ} (hb : 0 < b) (c : ℝ) : Integrable (bell b c) := by
  have := (bell_zero_integrable hb).comp_sub_right c
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp [bell]

theorem bell_far {b : ℝ} (hb : 0 < b) (c : ℝ) : Tendsto (bell b c) (comap (fun x : ℝ => |x|) atTop) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => b * (|x| - |c|)) (comap (fun x : ℝ => |x|) atTop) atTop := (tendsto_atTop_add_const_right _ (-|c|) tendsto_comap).const_mul_atTop hb
  refine squeeze_zero' (Eventually.of_forall fun x => (bell_pos b c x).le) ?_ (Real.tendsto_exp_neg_atTop_nhds_zero.comp h)
  filter_upwards [tendsto_comap.eventually_ge_atTop (|c| + 1)] with x hx
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have t : |x| - |c| ≤ |x - c| := abs_sub_abs_le_abs_sub x c
  have : |x| - |c| ≤ (x - c) ^ 2 := by
    rw [← sq_abs (x - c)]
    nlinarith
  exact mul_le_mul_of_nonneg_left this hb.le

theorem whole {f : ℝ → ℂ} (hf : Integrable f) : Tendsto (fun n : ℕ => ∫ x in (-(n : ℝ))..n, f x) atTop (𝓝 (∫ x, f x)) := by
  have e : ∀ n : ℕ, ∫ x in (-(n : ℝ))..n, f x = ∫ x, (Ioc (-(n : ℝ)) n).indicator f x := fun n => by
    rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]), integral_indicator measurableSet_Ioc]
  simp only [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖) (Eventually.of_forall fun n => hf.aestronglyMeasurable.indicator measurableSet_Ioc) (Eventually.of_forall fun n => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _) hf.norm (Eventually.of_forall fun x => ?_)
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨m, hm⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop m] with n hn
  have : |x| < n := hm.trans_le (by exact_mod_cast hn)
  rw [abs_lt] at this
  exact (indicator_of_mem (s := Ioc (-(n : ℝ)) n) ⟨this.1, this.2.le⟩ f).symm

/-- **The line of integration can be moved up.** -/
theorem up {H : ℂ → ℂ} {b c C : ℝ} (hb : 0 < b) (smooth : DifferentiableOn ℂ H {ζ | 0 ≤ ζ.im ∧ ζ.im ≤ 1}) (low : ∀ x y : ℝ, 0 ≤ y → y ≤ 1 → ‖H (x + y * Complex.I)‖ ≤ C * bell b c x) :
    Integrable (fun x : ℝ => H x) ∧ Integrable (fun x : ℝ => H (x + Complex.I)) ∧ ∫ x : ℝ, H x = ∫ x : ℝ, H (x + Complex.I) := by
  have cont : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → Continuous fun x : ℝ => H (x + y * Complex.I) := fun y h0 h1 =>
    smooth.continuousOn.comp_continuous (by fun_prop) fun x => by simp [h0, h1]
  have int : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → Integrable fun x : ℝ => H (x + y * Complex.I) := fun y h0 h1 =>
    ((bell_integrable hb c).const_mul C).mono' (cont y h0 h1).aestronglyMeasurable (Eventually.of_forall fun x => low x y h0 h1)
  have i0 := int 0 le_rfl zero_le_one
  have i1 := int 1 zero_le_one le_rfl
  have side : ∀ s : ℕ → ℝ, (∀ n, |s n| = n) → Tendsto (fun n => ∫ y : ℝ in (0 : ℝ)..1, H (s n + y * Complex.I)) atTop (𝓝 0) := fun s hs => by
    have t : Tendsto (fun n => C * bell b c (s n)) atTop (𝓝 0) := by
      have : Tendsto s atTop (comap (fun x : ℝ => |x|) atTop) := tendsto_comap_iff.mpr (by simpa [Function.comp_def, hs] using tendsto_natCast_atTop_atTop)
      simpa using ((bell_far hb c).comp this).const_mul C
    refine squeeze_zero_norm (fun n => ?_) t
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := fun y : ℝ => H (s n + y * Complex.I)) (C := C * bell b c (s n)) fun y hy => by
      rw [uIoc_of_le zero_le_one] at hy
      exact low (s n) y hy.1.le hy.2
    simpa using this
  have rect : ∀ n : ℕ, (∫ x : ℝ in (-(n : ℝ))..n, H (x + (0 : ℝ) * Complex.I)) - (∫ x : ℝ in (-(n : ℝ))..n, H (x + (1 : ℝ) * Complex.I)) + Complex.I • (∫ y : ℝ in (0 : ℝ)..1, H ((n : ℝ) + y * Complex.I)) - Complex.I • (∫ y : ℝ in (0 : ℝ)..1, H ((-(n : ℝ) : ℝ) + y * Complex.I)) = 0 := fun n => by
    have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H ⟨-(n : ℝ), 0⟩ ⟨n, 1⟩ (smooth.mono fun ζ hζ => by
      have := (Complex.mem_reProdIm.mp hζ).2
      simp only [uIcc_of_le (zero_le_one (α := ℝ))] at this
      exact this)
    exact this
  have l := (((whole i0).sub (whole i1)).add ((side (fun n => (n : ℝ)) fun n => abs_of_nonneg (Nat.cast_nonneg n)).const_smul Complex.I)).sub ((side (fun n => -(n : ℝ)) fun n => by rw [abs_neg]; exact abs_of_nonneg (Nat.cast_nonneg n)).const_smul Complex.I)
  have z := tendsto_nhds_unique (l.congr rect) tendsto_const_nhds
  simp only [smul_zero, add_zero, sub_zero, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul] at z i0 i1
  exact ⟨i0, i1, sub_eq_zero.mp z⟩

#print axioms bell_pos
#print axioms bell_continuous
#print axioms bell_zero_integrable
#print axioms bell_integrable
#print axioms bell_far
#print axioms whole
#print axioms up
end Window
