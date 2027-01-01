import Fieldenergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/- **A solution of the equation of one size and interacting fields, as a sum of plane waves.**

The variables are the size `a` and the fields `f`. The equation is `∑ Ψ_xx - Ψ_aa = Ψ + b Ψ`. The potential `b` is a sum of plane waves in the fields, `∑ b k a exp (i θ k f)`, over all rows `k` of `n` whole numbers, and its values are operators (`whole`). The start at the size `a₀` is also such a sum.

**What is proved.** A sum of functions has the sum of their slopes as its slope, if the terms and their slopes have bounds that can be added up (`sum_slopes`). One tone with a source has an explicit solution (`wave_slope`, `wave_slope₁`, `wave_le`). The solution of the whole equation is the sum of steps: the first step has the start and no source, and the source of each other step is the potential times the step before (`iter`). The bounds of all steps and all tones can be added up (`top_sum`), because the step `j` has the factor `1 / j!`. So the sum has two continuous slopes and solves the equation for all sizes and all fields (`waves`). What is asked is that the bounds of the tones, times a weight that is at least the square of the speed of the tone, can be added up (`Tones`).

**What this does not show.** It is not shown here which potentials and which starts are such sums; this is in `Fieldtones`. The solution repeats itself in the fields, as the plane waves do. -/
namespace Fieldwaves
open MeasureTheory Set Topology Function Manyheavy Movingwave
open Fieldenergy (join join_zero join_succ join_all join_size join_place)

/-! ### Part A. Sums of many terms, term by term -/

section
variable {ι X : Type*} [NormedAddCommGroup X] [CompleteSpace X]

/-- **The limit of a sum is the sum of the limits,** if the terms have bounds that can be added up. -/
theorem sum_limit {Y : Type*} {l : Filter Y} {F : Y → ι → X} {G : ι → X} {u : ι → ℝ} (su : Summable u) (lim : ∀ i, Filter.Tendsto (fun y => F y i) l (𝓝 (G i))) (le : ∀ᶠ y in l, ∀ i, ‖F y i‖ ≤ u i) :
    Filter.Tendsto (fun y => ∑' i, F y i) l (𝓝 (∑' i, G i)) := by
  rcases l.eq_or_neBot with rfl | ne
  · exact Filter.tendsto_bot
  have leG : ∀ i, ‖G i‖ ≤ u i := fun i => le_of_tendsto (lim i).norm (le.mono fun y h => h i)
  have sG : Summable G := su.of_norm_bounded leG
  refine Metric.tendsto_nhds.mpr fun ε ε0 => ?_
  obtain ⟨s, hs⟩ := (((tendsto_order.mp su.hasSum).1 (∑' i, u i - ε / 3) (by linarith)).exists)
  have t1 : Filter.Tendsto (fun y => ∑ i ∈ s, F y i) l (𝓝 (∑ i ∈ s, G i)) := tendsto_finset_sum _ fun i _ => lim i
  have rest : ∀ {H : ι → X}, (∀ i, ‖H i‖ ≤ u i) → ‖∑' i, H i - ∑ i ∈ s, H i‖ < ε / 3 := fun {H} hH => by
    have sH : Summable H := su.of_norm_bounded hH
    have e := sH.sum_add_tsum_compl (s := s)
    have e' := su.sum_add_tsum_compl (s := s)
    have b : ‖∑' i : ↑((s : Set ι)ᶜ), H i‖ ≤ ∑' i : ↑((s : Set ι)ᶜ), u i := tsum_of_norm_bounded (su.subtype _).hasSum fun i => hH i
    rw [← e, add_sub_cancel_left]
    linarith
  filter_upwards [Metric.tendsto_nhds.mp t1 (ε / 3) (by linarith), le] with y h1 h2
  rw [dist_eq_norm] at h1 ⊢
  have r1 := rest h2
  have r2 := rest leG
  have e : ∑' i, F y i - ∑' i, G i = (∑' i, F y i - ∑ i ∈ s, F y i) + (∑ i ∈ s, F y i - ∑ i ∈ s, G i) - (∑' i, G i - ∑ i ∈ s, G i) := by abel
  rw [e]
  exact (norm_sub_le _ _).trans_lt (by linarith [norm_add_le (∑' i, F y i - ∑ i ∈ s, F y i) (∑ i ∈ s, F y i - ∑ i ∈ s, G i)])

/-- The terms have bounds on each bounded set that can be added up. -/
def Bounds {m : ℕ} (g : ι → (Fin m → ℝ) → X) : Prop := ∀ ρ : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i q, ‖q‖ ≤ ρ → ‖g i q‖ ≤ u i

/-- Such a sum is continuous if its terms are. -/
theorem sum_cont {m : ℕ} {g : ι → (Fin m → ℝ) → X} (c : ∀ i, Continuous (g i)) (b : Bounds g) : Continuous fun q => ∑' i, g i q := by
  refine continuous_iff_continuousAt.mpr fun q => ?_
  obtain ⟨u, su, hu⟩ := b (‖q‖ + 1)
  refine sum_limit su (fun i => (c i).continuousAt) ?_
  filter_upwards [(continuous_norm.tendsto q).eventually (Iio_mem_nhds (by linarith : ‖q‖ < ‖q‖ + 1))] with p hp i
  exact hu i p (le_of_lt hp)

/-- **The slope of a sum is the sum of the slopes.** -/
theorem sum_slopes [NormedSpace ℝ X] {m : ℕ} {e : Fin m → ℝ} {g g' : ι → (Fin m → ℝ) → X} (b : Bounds g) (b' : Bounds g') (d : ∀ i, Slope e (g i) (g' i)) : Slope e (fun q => ∑' i, g i q) fun q => ∑' i, g' i q := fun q => by
  obtain ⟨u, su, hu⟩ := b (‖q‖ + ‖e‖)
  obtain ⟨v, sv, hv⟩ := b' (‖q‖ + ‖e‖)
  have near : ∀ t : ℝ, |t| ≤ 1 → ‖q + t • e‖ ≤ ‖q‖ + ‖e‖ := fun t ht => (norm_add_le _ _).trans (by
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_right ht (norm_nonneg e)
    linarith)
  rw [hasDerivAt_iff_tendsto_slope]
  have ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < 1 := nhdsWithin_le_nhds (by
    have := (continuous_abs (G := ℝ)).tendsto 0
    rw [abs_zero] at this
    exact this.eventually (Iio_mem_nhds one_pos))
  have sum : ∀ t : ℝ, |t| ≤ 1 → Summable fun i => g i (q + t • e) := fun t ht => su.of_norm_bounded fun i => hu i _ (near t ht)
  have eq : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∑' i, slope (fun t : ℝ => g i (q + t • e)) 0 t = slope (fun t : ℝ => ∑' i, g i (q + t • e)) 0 t := by
    filter_upwards [ev] with t ht
    simp only [slope_def_module]
    rw [← (sum t ht.le).tsum_sub (sum 0 (by simp)), ((sum t ht.le).sub (sum 0 (by simp))).tsum_const_smul]
  refine Filter.Tendsto.congr' eq (sum_limit sv (fun i => hasDerivAt_iff_tendsto_slope.mp (d i q)) ?_)
  filter_upwards [ev, self_mem_nhdsWithin] with t ht t0 i
  have m := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ => g i (q + t • e)) (f' := fun t : ℝ => g' i (q + t • e)) (C := v i) (fun z _ => ((d i).line q z).hasDerivWithinAt) (fun z hz => hv i _ (near z (abs_le.mpr hz))) (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by simp) (abs_le.mp ht.le)
  have t0' : 0 < ‖t - 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr t0)
  rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀ t0', mul_comm]
  exact m
end

/-! ### Part B. One tone with a source -/

section
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {a₀ ω : ℝ} {h : ℝ → W}

/-- What grows at most like a power has a sum that grows at most like the next power, to one side. -/
theorem grown_up {h : ℝ → W} {η : ℝ} {j : ℕ} (le : ∀ s, ‖h s‖ ≤ η * (|s - a₀| ^ j / j.factorial)) {a : ℝ} (ha : a₀ ≤ a) : ‖∫ s in a₀..a, h s‖ ≤ η * (|a - a₀| ^ (j + 1) / (j + 1).factorial) := by
  have d : ∀ s, HasDerivAt (fun s => η * ((s - a₀) ^ (j + 1) / (j + 1).factorial)) (η * ((s - a₀) ^ j / j.factorial)) s := fun s => by
    have := ((((hasDerivAt_id s).sub_const a₀).pow (j + 1)).div_const ((j + 1).factorial : ℝ)).const_mul η
    refine this.congr_deriv ?_
    have f0 : (j.factorial : ℝ) ≠ 0 := by positivity
    simp only [Nat.factorial_succ, Nat.cast_mul, id, Nat.add_sub_cancel]
    field_simp
  have c : Continuous fun s => η * ((s - a₀) ^ j / j.factorial) := by fun_prop
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a₀) (b := a) (fun s _ => d s) (c.intervalIntegrable _ _)
  have m := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := h) ha (Filter.Eventually.of_forall fun s hs => by
    have := le s
    rwa [abs_of_nonneg (by linarith [hs.1])] at this) (c.intervalIntegrable _ _)
  rw [i] at m
  rw [abs_of_nonneg (by linarith)]
  simpa using m

/-- The same to both sides. -/
theorem grown {h : ℝ → W} {η : ℝ} {j : ℕ} (le : ∀ s, ‖h s‖ ≤ η * (|s - a₀| ^ j / j.factorial)) (a : ℝ) : ‖∫ s in a₀..a, h s‖ ≤ η * (|a - a₀| ^ (j + 1) / (j + 1).factorial) := by
  rcases le_total a₀ a with l | l
  · exact grown_up le l
  · have m := grown_up (h := fun s => h (2 * a₀ - s)) (a := 2 * a₀ - a) (a₀ := a₀) (η := η) (j := j) (fun s => by
      have := le (2 * a₀ - s)
      rwa [show 2 * a₀ - s - a₀ = -(s - a₀) by ring, abs_neg] at this) (by linarith)
    rw [intervalIntegral.integral_comp_sub_left (fun s => h s), show 2 * a₀ - (2 * a₀ - a) = a by ring, show 2 * a₀ - a₀ = a₀ by ring, intervalIntegral.integral_symm, norm_neg, show 2 * a₀ - a - a₀ = -(a - a₀) by ring, abs_neg] at m
    exact m

/-- The answer of one tone to the source `h`. -/
noncomputable def wave (ω a₀ : ℝ) (h : ℝ → W) (a : ℝ) : W := (ω⁻¹ * Real.cos (ω * a)) • (∫ s in a₀..a, Real.sin (ω * s) • h s) - (ω⁻¹ * Real.sin (ω * a)) • ∫ s in a₀..a, Real.cos (ω * s) • h s

/-- Its slope. -/
noncomputable def wave₁ (ω a₀ : ℝ) (h : ℝ → W) (a : ℝ) : W := -(Real.sin (ω * a) • ∫ s in a₀..a, Real.sin (ω * s) • h s) - Real.cos (ω * a) • ∫ s in a₀..a, Real.cos (ω * s) • h s

theorem sum_line [CompleteSpace W] {g : ℝ → W} (c : Continuous g) (a : ℝ) : HasDerivAt (fun a => ∫ s in a₀..a, g s) (g a) a :=
  intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem sin_line (ω a : ℝ) : HasDerivAt (fun a => Real.sin (ω * a)) (Real.cos (ω * a) * ω) a := by
  simpa using ((hasDerivAt_id a).const_mul ω).sin

theorem cos_line (ω a : ℝ) : HasDerivAt (fun a => Real.cos (ω * a)) (-Real.sin (ω * a) * ω) a := by
  simpa using ((hasDerivAt_id a).const_mul ω).cos

theorem wave_slope [CompleteSpace W] (ω0 : ω ≠ 0) (c : Continuous h) (a : ℝ) : HasDerivAt (wave ω a₀ h) (wave₁ ω a₀ h a) a := by
  have p := sum_line (a₀ := a₀) (g := fun s => Real.sin (ω * s) • h s) (by fun_prop) a
  have q := sum_line (a₀ := a₀) (g := fun s => Real.cos (ω * s) • h s) (by fun_prop) a
  refine ((((cos_line ω a).const_mul ω⁻¹).smul p).sub (((sin_line ω a).const_mul ω⁻¹).smul q)).congr_deriv ?_
  rw [wave₁, show ω⁻¹ * (-Real.sin (ω * a) * ω) = -Real.sin (ω * a) by field_simp, show ω⁻¹ * (Real.cos (ω * a) * ω) = Real.cos (ω * a) by field_simp]
  module

theorem wave_slope₁ [CompleteSpace W] (ω0 : ω ≠ 0) (c : Continuous h) (a : ℝ) : HasDerivAt (wave₁ ω a₀ h) (-(ω ^ 2 • wave ω a₀ h a) - h a) a := by
  have p := sum_line (a₀ := a₀) (g := fun s => Real.sin (ω * s) • h s) (by fun_prop) a
  have q := sum_line (a₀ := a₀) (g := fun s => Real.cos (ω * s) • h s) (by fun_prop) a
  refine (((sin_line ω a).smul p).neg.sub ((cos_line ω a).smul q)).congr_deriv ?_
  have e : h a = (Real.sin (ω * a) ^ 2 + Real.cos (ω * a) ^ 2) • h a := by rw [Real.sin_sq_add_cos_sq, one_smul]
  rw [wave, smul_sub, smul_smul (ω ^ 2), smul_smul (ω ^ 2), show ω ^ 2 * (ω⁻¹ * Real.cos (ω * a)) = ω * Real.cos (ω * a) by field_simp, show ω ^ 2 * (ω⁻¹ * Real.sin (ω * a)) = ω * Real.sin (ω * a) by field_simp]
  linear_combination (norm := module) e

/-- A sum over one tone times the source. -/
theorem part_le {η : ℝ} {j : ℕ} (le : ∀ s, ‖h s‖ ≤ η * (|s - a₀| ^ j / j.factorial)) {g : ℝ → ℝ} (g1 : ∀ s, |g s| ≤ 1) (a : ℝ) : ‖∫ s in a₀..a, g s • h s‖ ≤ η * (|a - a₀| ^ (j + 1) / (j + 1).factorial) :=
  grown (fun s => by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (g1 s)).trans (le s)) a

theorem wave_le (ω1 : 1 ≤ ω) {η : ℝ} {j : ℕ} (le : ∀ s, ‖h s‖ ≤ η * (|s - a₀| ^ j / j.factorial)) (a : ℝ) : ‖wave ω a₀ h a‖ ≤ 2 * η * (|a - a₀| ^ (j + 1) / (j + 1).factorial) := by
  have p := part_le le (g := fun s => Real.sin (ω * s)) (fun s => Real.abs_sin_le_one _) a
  have q := part_le le (g := fun s => Real.cos (ω * s)) (fun s => Real.abs_cos_le_one _) a
  have i : |ω⁻¹| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ ω1
  have m : ∀ r : ℝ, |r| ≤ 1 → |ω⁻¹ * r| ≤ 1 := fun r hr => by rw [abs_mul]; exact mul_le_one₀ i (abs_nonneg _) hr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have := mul_le_of_le_one_left (norm_nonneg (∫ s in a₀..a, Real.sin (ω * s) • h s)) (m _ (Real.abs_cos_le_one (ω * a)))
  have := mul_le_of_le_one_left (norm_nonneg (∫ s in a₀..a, Real.cos (ω * s) • h s)) (m _ (Real.abs_sin_le_one (ω * a)))
  linarith

theorem wave₁_le {η : ℝ} {j : ℕ} (le : ∀ s, ‖h s‖ ≤ η * (|s - a₀| ^ j / j.factorial)) (a : ℝ) : ‖wave₁ ω a₀ h a‖ ≤ 2 * η * (|a - a₀| ^ (j + 1) / (j + 1).factorial) := by
  have p := part_le le (g := fun s => Real.sin (ω * s)) (fun s => Real.abs_sin_le_one _) a
  have q := part_le le (g := fun s => Real.cos (ω * s)) (fun s => Real.abs_cos_le_one _) a
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have := mul_le_of_le_one_left (norm_nonneg (∫ s in a₀..a, Real.sin (ω * s) • h s)) (Real.abs_sin_le_one (ω * a))
  have := mul_le_of_le_one_left (norm_nonneg (∫ s in a₀..a, Real.cos (ω * s) • h s)) (Real.abs_cos_le_one (ω * a))
  linarith

/-- One tone without a source, with the start `x` and the slope `y` at `a₀`. -/
noncomputable def free (ω a₀ : ℝ) (x y : W) (a : ℝ) : W := Real.cos (ω * (a - a₀)) • x + (ω⁻¹ * Real.sin (ω * (a - a₀))) • y

noncomputable def free₁ (ω a₀ : ℝ) (x y : W) (a : ℝ) : W := -((ω * Real.sin (ω * (a - a₀))) • x) + Real.cos (ω * (a - a₀)) • y

theorem free_slope (ω0 : ω ≠ 0) (x y : W) (a : ℝ) : HasDerivAt (free ω a₀ x y) (free₁ ω a₀ x y a) a := by
  have p := (cos_line ω (a - a₀)).comp_sub_const a a₀
  have q := (sin_line ω (a - a₀)).comp_sub_const a a₀
  refine ((p.smul_const x).add ((q.const_mul ω⁻¹).smul_const y)).congr_deriv ?_
  rw [free₁, show ω⁻¹ * (Real.cos (ω * (a - a₀)) * ω) = Real.cos (ω * (a - a₀)) by field_simp]
  module

theorem free_slope₁ (ω0 : ω ≠ 0) (x y : W) (a : ℝ) : HasDerivAt (free₁ ω a₀ x y) (-(ω ^ 2 • free ω a₀ x y a)) a := by
  have p := (cos_line ω (a - a₀)).comp_sub_const a a₀
  have q := (sin_line ω (a - a₀)).comp_sub_const a a₀
  refine (((q.const_mul ω).smul_const x).neg.add (p.smul_const y)).congr_deriv ?_
  rw [free, smul_add, smul_smul, smul_smul, show ω ^ 2 * (ω⁻¹ * Real.sin (ω * (a - a₀))) = ω * Real.sin (ω * (a - a₀)) by field_simp]
  module

theorem free_le (ω1 : 1 ≤ ω) (x y : W) (a : ℝ) : ‖free ω a₀ x y a‖ ≤ ‖x‖ + ‖y‖ := by
  have i : |ω⁻¹| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ ω1
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)) (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ i (abs_nonneg _) (Real.abs_sin_le_one _)))

theorem free₁_le (ω1 : 1 ≤ ω) (x y : W) (a : ℝ) : ‖free₁ ω a₀ x y a‖ ≤ ω * (‖x‖ + ‖y‖) := by
  have w0 : 0 ≤ ω := by linarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg w0, mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right w0 (Real.abs_sin_le_one _)) (norm_nonneg _)) ((mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans (le_mul_of_one_le_left (norm_nonneg _) ω1))
end

/-! ### Part C. Weights -/

section
variable {Λ : Type*} [AddCommGroup Λ] {w β γ : Λ → ℝ}

/-- The pairs `(k, l)` and the pairs `(k - l, l)`. -/
def shear (Λ : Type*) [AddCommGroup Λ] : Λ × Λ ≃ Λ × Λ where
  toFun p := (p.1 - p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- **A product of two weighted sums.** -/
theorem spread (w0 : ∀ k, 0 ≤ w k) (sub : ∀ k l, w (k + l) ≤ w k * w l) (β0 : ∀ k, 0 ≤ β k) (γ0 : ∀ k, 0 ≤ γ k) (sβ : Summable fun k => w k * β k) (sγ : Summable fun k => w k * γ k) :
    Summable (fun p : Λ × Λ => w p.1 * (β (p.1 - p.2) * γ p.2)) ∧ ∑' p : Λ × Λ, w p.1 * (β (p.1 - p.2) * γ p.2) ≤ (∑' k, w k * β k) * ∑' k, w k * γ k := by
  have s := Summable.mul_of_nonneg sβ sγ (fun k => mul_nonneg (w0 k) (β0 k)) fun k => mul_nonneg (w0 k) (γ0 k)
  have s' := (shear Λ).summable_iff.mpr s
  have le : ∀ p : Λ × Λ, w p.1 * (β (p.1 - p.2) * γ p.2) ≤ ((fun q : Λ × Λ => w q.1 * β q.1 * (w q.2 * γ q.2)) ∘ shear Λ) p := fun p => by
    have := mul_le_mul_of_nonneg_right (sub (p.1 - p.2) p.2) (mul_nonneg (β0 (p.1 - p.2)) (γ0 p.2))
    rw [sub_add_cancel] at this
    refine this.trans (le_of_eq ?_)
    simp only [comp, shear, Equiv.coe_fn_mk]
    ring
  have S := Summable.of_nonneg_of_le (fun p => mul_nonneg (w0 _) (mul_nonneg (β0 _) (γ0 _))) le s'
  refine ⟨S, (S.tsum_le_tsum le s').trans (le_of_eq ?_)⟩
  rw [sβ.tsum_mul_tsum sγ s]
  exact (shear Λ).tsum_eq fun q : Λ × Λ => w q.1 * β q.1 * (w q.2 * γ q.2)
end

/-! ### Part D. The steps towards the solution -/

section
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {Λ : Type*} [AddCommGroup Λ]

/-- The tones of a product. -/
noncomputable def pull (b : Λ → ℝ → W →L[ℂ] W) (c : Λ → ℝ → W) (k : Λ) (a : ℝ) : W := ∑' l, b (k - l) a (c l a)

/-- **The steps.** The first one has the start and no source. The source of each other one is the product with the one before. -/
noncomputable def iter (ω : Λ → ℝ) (b : Λ → ℝ → W →L[ℂ] W) (a₀ : ℝ) (x y : Λ → W) : ℕ → Λ → ℝ → W
  | 0 => fun k => free (ω k) a₀ (x k) (y k)
  | j + 1 => fun k => wave (ω k) a₀ (pull b (iter ω b a₀ x y j) k)

/-- The source of each step. -/
noncomputable def src (ω : Λ → ℝ) (b : Λ → ℝ → W →L[ℂ] W) (a₀ : ℝ) (x y : Λ → W) : ℕ → Λ → ℝ → W
  | 0 => fun _ _ => 0
  | j + 1 => pull b (iter ω b a₀ x y j)

/-- The slopes of the steps. -/
noncomputable def iter₁ (ω : Λ → ℝ) (b : Λ → ℝ → W →L[ℂ] W) (a₀ : ℝ) (x y : Λ → W) : ℕ → Λ → ℝ → W
  | 0 => fun k => free₁ (ω k) a₀ (x k) (y k)
  | j + 1 => fun k => wave₁ (ω k) a₀ (pull b (iter ω b a₀ x y j) k)

/-- Bounds for the steps. -/
noncomputable def most (β : Λ → ℝ) (x y : Λ → W) : ℕ → Λ → ℝ
  | 0 => fun k => ‖x k‖ + ‖y k‖
  | j + 1 => fun k => 2 * ∑' l, β (k - l) * most β x y j l

/-- **What is asked of the tones.** `w` is a weight, `ω` the speeds of the tones, `b` the tones of the potential with the bounds `β`, and `x` and `y` the tones of the start. -/
structure Tones (w ω β : Λ → ℝ) (b : Λ → ℝ → W →L[ℂ] W) (x y : Λ → W) (c : ℝ) : Prop where
  w1 : ∀ k, 1 ≤ w k
  sub : ∀ k l, w (k + l) ≤ w k * w l
  ω1 : ∀ k, 1 ≤ ω k
  ωw : ∀ k, ω k ^ 2 ≤ c * w k
  cont : ∀ k, Continuous (b k)
  le : ∀ k a, ‖b k a‖ ≤ β k
  sumb : Summable fun k => w k * β k
  sumx : Summable fun k => w k * ‖x k‖
  sumy : Summable fun k => w k * ‖y k‖

variable {w ω β : Λ → ℝ} {b : Λ → ℝ → W →L[ℂ] W} {x y : Λ → W} {c a₀ : ℝ}

theorem Tones.β0 (T : Tones w ω β b x y c) (k : Λ) : 0 ≤ β k := (norm_nonneg _).trans (T.le k 0)
theorem Tones.w0 (T : Tones w ω β b x y c) (k : Λ) : 0 ≤ w k := zero_le_one.trans (T.w1 k)

theorem most_nonneg (T : Tones w ω β b x y c) (j : ℕ) (k : Λ) : 0 ≤ most β x y j k := by
  induction j generalizing k with
  | zero => exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  | succ j ih => exact mul_nonneg two_pos.le (tsum_nonneg fun l => mul_nonneg (T.β0 _) (ih l))

/-- **The weighted bounds of each step can be added up.** -/
theorem most_sum (T : Tones w ω β b x y c) (j : ℕ) : Summable (fun k => w k * most β x y j k) ∧ ∑' k, w k * most β x y j k ≤ (2 * ∑' k, w k * β k) ^ j * ∑' k, w k * (‖x k‖ + ‖y k‖) := by
  induction j with
  | zero =>
    refine ⟨?_, by rw [pow_zero, one_mul]; exact le_rfl⟩
    simpa only [most, mul_add] using T.sumx.add T.sumy
  | succ j ih =>
    obtain ⟨S, le⟩ := spread T.w0 T.sub T.β0 (most_nonneg T j) T.sumb ih.1
    have e : ∀ k, w k * most β x y (j + 1) k = 2 * ∑' l, w k * (β (k - l) * most β x y j l) := fun k => by
      rw [tsum_mul_left, most]; ring
    simp only [e]
    refine ⟨S.prod.mul_left 2, ?_⟩
    rw [tsum_mul_left, ← S.tsum_prod, pow_succ']
    have B0 : 0 ≤ ∑' k, w k * β k := tsum_nonneg fun k => mul_nonneg (T.w0 k) (T.β0 k)
    have := le.trans (mul_le_mul_of_nonneg_left ih.2 B0)
    linarith

/-- For each tone the bounds of the product can be added up. -/
theorem most_row (T : Tones w ω β b x y c) (j : ℕ) (k : Λ) : Summable fun l => β (k - l) * most β x y j l := by
  have S := (spread T.w0 T.sub T.β0 (most_nonneg T j) T.sumb (most_sum T j).1).1.prod_factor k
  have w0 : w k ≠ 0 := (zero_lt_one.trans_le (T.w1 k)).ne'
  exact (summable_mul_left_iff w0).mp S

theorem most_start (T : Tones w ω β b x y c) (j : ℕ) : Summable (most β x y j) :=
  Summable.of_nonneg_of_le (most_nonneg T j) (fun k => le_mul_of_one_le_left (most_nonneg T j k) (T.w1 k)) (most_sum T j).1

variable [CompleteSpace W]

/-- A product with something continuous that has bounds is continuous and has bounds. -/
theorem pull_le (T : Tones w ω β b x y c) {j : ℕ} {u : Λ → ℝ → W} (cu : ∀ k, Continuous (u k)) (le : ∀ k a, ‖u k a‖ ≤ most β x y j k * (|a - a₀| ^ j / j.factorial)) (k : Λ) :
    Continuous (pull b u k) ∧ ∀ a, (Summable fun l => b (k - l) a (u l a)) ∧ ‖pull b u k a‖ ≤ most β x y (j + 1) k / 2 * (|a - a₀| ^ j / j.factorial) := by
  have S := most_row T j k
  have t : ∀ l a, ‖b (k - l) a (u l a)‖ ≤ β (k - l) * most β x y j l * (|a - a₀| ^ j / j.factorial) := fun l a => by
    rw [mul_assoc]
    exact ((b (k - l) a).le_opNorm _).trans (mul_le_mul (T.le _ _) (le l a) (norm_nonneg _) (T.β0 _))
  constructor
  · refine continuous_iff_continuousAt.mpr fun a => ?_
    refine sum_limit (S.mul_right ((|a - a₀| + 1) ^ j / j.factorial)) (fun l => (((T.cont (k - l)).clm_apply (cu l)).continuousAt)) ?_
    have c : Continuous fun a : ℝ => |a - a₀| := by fun_prop
    filter_upwards [(c.tendsto a).eventually (Iio_mem_nhds (by linarith : |a - a₀| < |a - a₀| + 1))] with z hz l
    refine (t l z).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (T.β0 _) (most_nonneg T j l)))
    have := pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hz) j
    gcongr
  · intro a
    refine ⟨(S.mul_right _).of_norm_bounded fun l => t l a, ?_⟩
    refine (tsum_of_norm_bounded (S.mul_right (|a - a₀| ^ j / j.factorial)).hasSum fun l => t l a).trans (le_of_eq ?_)
    rw [tsum_mul_right, most]; ring

/-- **Each step is continuous and has its bound.** -/
theorem iter_le (T : Tones w ω β b x y c) (j : ℕ) (k : Λ) : Continuous (iter ω b a₀ x y j k) ∧ ∀ a, ‖iter ω b a₀ x y j k a‖ ≤ most β x y j k * (|a - a₀| ^ j / j.factorial) := by
  induction j generalizing k with
  | zero =>
    refine ⟨by simp only [iter]; unfold free; fun_prop, fun a => ?_⟩
    simpa [iter, most] using free_le (a₀ := a₀) (T.ω1 k) (x k) (y k) a
  | succ j ih =>
    have p := pull_le T (fun k => (ih k).1) (fun k => (ih k).2) k
    have ω0 : ω k ≠ 0 := (zero_lt_one.trans_le (T.ω1 k)).ne'
    refine ⟨continuous_iff_continuousAt.mpr fun a => (wave_slope ω0 p.1 a).continuousAt, fun a => ?_⟩
    have := wave_le (a₀ := a₀) (T.ω1 k) (fun s => (p.2 s).2) a
    rwa [mul_div_cancel₀ _ (two_ne_zero)] at this

theorem src_cont (T : Tones w ω β b x y c) (j : ℕ) (k : Λ) : Continuous (src ω b a₀ x y j k) := by
  cases j with
  | zero => exact continuous_const
  | succ j => exact (pull_le T (fun k => (iter_le (a₀ := a₀) T j k).1) (fun k => (iter_le T j k).2) k).1

theorem iter_slope (T : Tones w ω β b x y c) (j : ℕ) (k : Λ) (a : ℝ) : HasDerivAt (iter ω b a₀ x y j k) (iter₁ ω b a₀ x y j k a) a := by
  have ω0 : ω k ≠ 0 := (zero_lt_one.trans_le (T.ω1 k)).ne'
  cases j with
  | zero => exact free_slope ω0 _ _ a
  | succ j => exact wave_slope ω0 (src_cont (a₀ := a₀) T (j + 1) k) a

/-- **Each step solves its equation.** -/
theorem iter_slope₁ (T : Tones w ω β b x y c) (j : ℕ) (k : Λ) (a : ℝ) : HasDerivAt (iter₁ ω b a₀ x y j k) (-(ω k ^ 2 • iter ω b a₀ x y j k a) - src ω b a₀ x y j k a) a := by
  have ω0 : ω k ≠ 0 := (zero_lt_one.trans_le (T.ω1 k)).ne'
  cases j with
  | zero => simpa [src] using free_slope₁ (a₀ := a₀) ω0 (x k) (y k) a
  | succ j => exact wave_slope₁ ω0 (src_cont (a₀ := a₀) T (j + 1) k) a

/-- One bound for all sizes up to the distance `A`. -/
noncomputable def top (ω β : Λ → ℝ) (x y : Λ → W) (A : ℝ) (p : ℕ × Λ) : ℝ := 2 * ω p.2 ^ 2 * most β x y p.1 p.2 * ((2 * A) ^ p.1 / p.1.factorial)

theorem power_le {A r : ℝ} (r0 : 0 ≤ r) (h : r ≤ A) (j : ℕ) : r ^ j / j.factorial ≤ (2 * A) ^ j / j.factorial := by
  have := pow_le_pow_left₀ r0 (by linarith : r ≤ 2 * A) j
  gcongr

theorem power_less {A r : ℝ} (A1 : 1 ≤ A) (r0 : 0 ≤ r) (h : r ≤ A) (j : ℕ) : r ^ j / j.factorial ≤ (2 * A) ^ (j + 1) / (j + 1).factorial := by
  have f0 : (0 : ℝ) < j.factorial := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, div_le_div_iff₀ f0 (by positivity)]
  have a : r ^ j ≤ A ^ j := pow_le_pow_left₀ r0 h j
  have b : ((j + 1 : ℕ) : ℝ) ≤ 2 ^ (j + 1) := by exact_mod_cast (Nat.lt_two_pow_self (n := j + 1)).le
  have c : r ^ j * ((j + 1 : ℕ) : ℝ) ≤ (2 * A) ^ (j + 1) := by
    rw [mul_pow, mul_comm, pow_succ A]
    have : A ^ j ≤ A ^ j * A := le_mul_of_one_le_right (by positivity) A1
    exact mul_le_mul b (a.trans this) (by positivity) (by positivity)
  calc r ^ j * (((j + 1 : ℕ) : ℝ) * j.factorial) = r ^ j * ((j + 1 : ℕ) : ℝ) * j.factorial := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c f0.le

section
variable {A a : ℝ}

theorem iter_top (T : Tones w ω β b x y c) (h : |a - a₀| ≤ A) (j : ℕ) (k : Λ) : ω k ^ 2 * ‖iter ω b a₀ x y j k a‖ ≤ top ω β x y A (j, k) / 2 := by
  have m := most_nonneg T j k
  have := ((iter_le (a₀ := a₀) T j k).2 a).trans (mul_le_mul_of_nonneg_left (power_le (abs_nonneg _) h j) m)
  have := mul_le_mul_of_nonneg_left this (sq_nonneg (ω k))
  refine this.trans (le_of_eq ?_)
  rw [top]; ring

theorem src_top (T : Tones w ω β b x y c) (A1 : 1 ≤ A) (h : |a - a₀| ≤ A) (j : ℕ) (k : Λ) : ‖src ω b a₀ x y j k a‖ ≤ top ω β x y A (j, k) / 2 := by
  have m := most_nonneg T j k
  have ω2 : 1 ≤ ω k ^ 2 := one_le_pow₀ (T.ω1 k)
  have P : 0 ≤ (2 * A) ^ j / j.factorial := by positivity
  cases j with
  | zero => simp only [src, norm_zero, top]; positivity
  | succ j =>
    have p := ((pull_le T (fun k => (iter_le (a₀ := a₀) T j k).1) (fun k => (iter_le T j k).2) k).2 a).2
    have q := p.trans (mul_le_mul_of_nonneg_left (power_less A1 (abs_nonneg _) h j) (by positivity))
    have r := mul_le_mul_of_nonneg_right ω2 (mul_nonneg m P)
    refine q.trans ?_
    simp only [top]
    nlinarith [mul_nonneg m P]

theorem iter₁_top (T : Tones w ω β b x y c) (h : |a - a₀| ≤ A) (j : ℕ) (k : Λ) : ω k * ‖iter₁ ω b a₀ x y j k a‖ ≤ top ω β x y A (j, k) := by
  have m := most_nonneg T j k
  have ω1 := T.ω1 k
  have A0 : 0 ≤ A := (abs_nonneg _).trans h
  have le : ‖iter₁ ω b a₀ x y j k a‖ ≤ ω k * most β x y j k * (|a - a₀| ^ j / j.factorial) := by
    cases j with
    | zero => simpa [iter₁, most] using free₁_le (a₀ := a₀) ω1 (x k) (y k) a
    | succ j =>
      have p := pull_le T (fun k => (iter_le (a₀ := a₀) T j k).1) (fun k => (iter_le T j k).2) k
      have q := wave₁_le (ω := ω k) (fun s => (p.2 s).2) a
      rw [mul_div_cancel₀ _ (two_ne_zero)] at q
      refine q.trans ?_
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) ω1
  have P := power_le (abs_nonneg _) h j
  have l2 := le.trans (mul_le_mul_of_nonneg_left P (by positivity))
  have l3 := mul_le_mul_of_nonneg_left l2 (zero_le_one.trans ω1)
  have l4 : 0 ≤ ω k ^ 2 * most β x y j k * ((2 * A) ^ j / j.factorial) := by positivity
  refine l3.trans ?_
  rw [top]
  linarith
end

omit [CompleteSpace W] in
theorem top_nonneg (T : Tones w ω β b x y c) {A : ℝ} (A0 : 0 ≤ A) (p : ℕ × Λ) : 0 ≤ top ω β x y A p := by
  have := most_nonneg T p.1 p.2
  unfold top; positivity

omit [CompleteSpace W] in
/-- **All bounds of all steps and all tones can be added up.** -/
theorem top_sum (T : Tones w ω β b x y c) {A : ℝ} (A0 : 0 ≤ A) : Summable (top ω β x y A) := by
  have c0 : 0 ≤ c := by
    have h1 := (sq_nonneg (ω 0)).trans (T.ωw 0)
    exact nonneg_of_mul_nonneg_left h1 (zero_lt_one.trans_le (T.w1 0))
  have le : ∀ j k, top ω β x y A (j, k) ≤ (2 * c * ((2 * A) ^ j / j.factorial)) * (w k * most β x y j k) := fun j k => by
    have := mul_le_mul_of_nonneg_right (T.ωw k) (mul_nonneg (most_nonneg T j k) (by positivity : 0 ≤ (2 * A) ^ j / j.factorial))
    rw [top]
    linarith
  have row : ∀ j, Summable fun k => top ω β x y A (j, k) := fun j => Summable.of_nonneg_of_le (fun k => top_nonneg T A0 _) (le j) ((most_sum T j).1.mul_left _)
  refine (summable_prod_of_nonneg fun p => top_nonneg T A0 p).mpr ⟨row, ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 2 * ∑' k, w k * β k := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = ∑' k, w k * (‖x k‖ + ‖y k‖) := ⟨_, rfl⟩
  refine Summable.of_nonneg_of_le (fun j => tsum_nonneg fun k => top_nonneg T A0 _) (fun j => ?_) ((Real.summable_pow_div_factorial (2 * A * S)).mul_left (2 * c * G))
  refine ((row j).tsum_le_tsum (le j) ((most_sum T j).1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left (most_sum T j).2 (by positivity)).trans (le_of_eq ?_)
  rw [← hS, ← hG, mul_pow (2 * A) S]; ring
end

/-! ### Part E. The solution as a sum of plane waves -/

section
variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- `Ψ` has the continuous slopes `Ψ₁ i`, and these have the continuous slopes `Ψ₂ i j`. -/
structure Two (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W) : Prop where
  cont : Continuous Ψ
  cont₁ : ∀ i, Continuous (Ψ₁ i)
  cont₂ : ∀ i j, Continuous (Ψ₂ i j)
  slope : ∀ i, Slope (along i) Ψ (Ψ₁ i)
  slope₁ : ∀ i j, Slope (along j) (Ψ₁ i) (Ψ₂ i j)

/-- The plane wave with the numbers `k`. -/
noncomputable def tone (θ : ℝ) (k : Fin n → ℤ) (f : Fin n → ℝ) : ℂ := Complex.exp (Complex.I * θ * ∑ x, (k x : ℂ) * f x)

/-- The speed of this tone. -/
noncomputable def pace (θ : ℝ) (k : Fin n → ℤ) : ℝ := √(θ ^ 2 * ∑ x, (k x : ℝ) ^ 2 + 1)

/-- The factor of a slope along the field at the place `x`. -/
noncomputable def mark (θ : ℝ) (k : Fin n → ℤ) (x : Fin n) : ℂ := Complex.I * θ * k x

theorem tone_cont (θ : ℝ) (k : Fin n → ℤ) : Continuous (tone θ k) := by unfold tone; fun_prop

theorem tone_norm (θ : ℝ) (k : Fin n → ℤ) (f : Fin n → ℝ) : ‖tone θ k f‖ = 1 := by
  rw [tone, show Complex.I * θ * ∑ x, (k x : ℂ) * f x = ((θ * ∑ x, (k x : ℝ) * f x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem tone_add (θ : ℝ) (k l : Fin n → ℤ) (f : Fin n → ℝ) : tone θ (k + l) f = tone θ k f * tone θ l f := by
  rw [tone, tone, tone, ← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun x _ => by simp only [Pi.add_apply]; push_cast; ring

theorem tone_slope (θ : ℝ) (k : Fin n → ℤ) (x : Fin n) : Slope (along x) (tone θ k) fun f => mark θ k x * tone θ k f := fun f => by
  have co : ∀ y, HasDerivAt (fun t : ℝ => (((f + t • along x) y : ℝ) : ℂ)) ((along x y : ℝ) : ℂ) 0 := fun y => by
    have : HasDerivAt (fun t : ℝ => (f + t • along x) y) (along x y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (along x y)).const_add (f y)
    exact this.ofReal_comp
  have s := ((HasDerivAt.fun_sum (u := Finset.univ) fun y _ => (co y).const_mul (k y : ℂ)).const_mul (Complex.I * θ)).cexp
  have e : ∑ y, (k y : ℂ) * ((along x y : ℝ) : ℂ) = k x := by
    rw [Finset.sum_eq_single x (fun y _ h => by rw [along_other h, Complex.ofReal_zero, mul_zero]) fun h => absurd (Finset.mem_univ x) h, along_self, Complex.ofReal_one, mul_one]
  refine s.congr_deriv ?_
  rw [e, zero_smul, add_zero]
  simp only [tone, mark]
  ring

theorem pace_sq (θ : ℝ) (k : Fin n → ℤ) : pace θ k ^ 2 = θ ^ 2 * ∑ x, (k x : ℝ) ^ 2 + 1 := Real.sq_sqrt (by positivity)

theorem pace_one (θ : ℝ) (k : Fin n → ℤ) : 1 ≤ pace θ k := Real.one_le_sqrt.mpr (by
  have : 0 ≤ θ ^ 2 * ∑ x, (k x : ℝ) ^ 2 := by positivity
  linarith)

theorem mark_le (θ : ℝ) (k : Fin n → ℤ) (x : Fin n) : ‖mark θ k x‖ ≤ pace θ k := by
  have e : ‖mark θ k x‖ = |θ * k x| := by
    rw [mark, show Complex.I * θ * k x = Complex.I * ((θ * k x : ℝ) : ℂ) by push_cast; ring, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [e]
  refine Real.abs_le_sqrt ?_
  have := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun x => (k x : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)) (sq_nonneg θ)
  rw [mul_pow]
  linarith

theorem mark_sq (θ : ℝ) (k : Fin n → ℤ) : ∑ x, mark θ k x * mark θ k x = -((pace θ k ^ 2 - 1 : ℝ) : ℂ) := by
  have : ∀ x, mark θ k x * mark θ k x = -((θ ^ 2 * (k x : ℝ) ^ 2 : ℝ) : ℂ) := fun x => by
    rw [mark]; push_cast
    linear_combination (θ : ℂ) ^ 2 * (k x : ℂ) ^ 2 * Complex.I_sq
  rw [Finset.sum_congr rfl fun x _ => this x, pace_sq, add_sub_cancel_right, Finset.mul_sum]
  push_cast
  rw [Finset.sum_neg_distrib]

/-- The field values of a point. -/
def tail (q : Fin (n + 1) → ℝ) : Fin n → ℝ := fun x => q x.succ

theorem tail_cont : Continuous (tail : (Fin (n + 1) → ℝ) → Fin n → ℝ) := by unfold tail; fun_prop

/-- A tone in the field times a function of the size. -/
noncomputable def part (θ : ℝ) (k : Fin n → ℤ) (u : ℝ → W) (q : Fin (n + 1) → ℝ) : W := tone θ k (tail q) • u (q 0)

theorem part_cont (θ : ℝ) (k : Fin n → ℤ) {u : ℝ → W} (c : Continuous u) : Continuous (part θ k u) :=
  ((tone_cont θ k).comp tail_cont).smul (c.comp (continuous_apply 0))

theorem part_norm (θ : ℝ) (k : Fin n → ℤ) (u : ℝ → W) (q : Fin (n + 1) → ℝ) : ‖part θ k u q‖ = ‖u (q 0)‖ := by rw [part, norm_smul, tone_norm, one_mul]

theorem part_size (θ : ℝ) (k : Fin n → ℤ) {u u' : ℝ → W} (d : ∀ a, HasDerivAt u (u' a) a) : Slope (along 0) (part θ k u) (part θ k u') := fun q => by
  have t : ∀ t : ℝ, tail (q + t • along 0) = tail q := fun t => by
    funext x; simp [tail, along, Fin.succ_ne_zero]
  have z : ∀ t : ℝ, (q + t • (along 0 : Fin (n + 1) → ℝ)) 0 = q 0 + t := fun t => by simp [along]
  simp only [part, t, z]
  have := (d (q 0 + 0)).comp_const_add (q 0) 0
  rw [add_zero] at this
  exact this.const_smul _

theorem part_place (θ : ℝ) (k : Fin n → ℤ) (u : ℝ → W) (x : Fin n) : Slope (along x.succ) (part θ k u) fun q => mark θ k x • part θ k u q := fun q => by
  have t : ∀ t : ℝ, tail (q + t • along x.succ) = tail q + t • along x := fun t => by
    funext y; simp [tail, along, Pi.single_apply]
  have z : ∀ t : ℝ, (q + t • along x.succ) 0 = q 0 := fun t => by simp [along, (Fin.succ_ne_zero x).symm]
  simp only [part, t, z, smul_smul]
  exact (tone_slope θ k x (tail q)).smul_const _

/-- Steps with slopes, as a term of the solution: the first slopes. -/
noncomputable def part₁ (θ : ℝ) (k : Fin n → ℤ) (u u' : ℝ → W) (i : Fin (n + 1)) (q : Fin (n + 1) → ℝ) : W := Fin.cases (part θ k u' q) (fun x => mark θ k x • part θ k u q) i

/-- The second slopes. -/
noncomputable def part₂ (θ : ℝ) (k : Fin n → ℤ) (u u' u'' : ℝ → W) (i j : Fin (n + 1)) (q : Fin (n + 1) → ℝ) : W :=
  Fin.cases (part₁ θ k u' u'' j q) (fun x => mark θ k x • part₁ θ k u u' j q) i

/-- **Each term has two slopes.** -/
theorem part_two (θ : ℝ) (k : Fin n → ℤ) {u u' u'' : ℝ → W} (c : Continuous u'') (d : ∀ a, HasDerivAt u (u' a) a) (d' : ∀ a, HasDerivAt u' (u'' a) a) : Two (part θ k u) (part₁ θ k u u') (part₂ θ k u u' u'') := by
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun a => (d a).continuousAt
  have cu' : Continuous u' := continuous_iff_continuousAt.mpr fun a => (d' a).continuousAt
  have c1 : ∀ {v v' : ℝ → W}, Continuous v → Continuous v' → ∀ i, Continuous (part₁ θ k v v' i) := fun cv cv' i => by
    refine Fin.cases ?_ (fun x => ?_) i
    · exact part_cont θ k cv'
    · exact (part_cont θ k cv).const_smul (mark θ k x)
  have s1 : ∀ {v v' : ℝ → W}, (∀ a, HasDerivAt v (v' a) a) → ∀ i, Slope (along i) (part θ k v) (part₁ θ k v v' i) := fun dv i => by
    refine Fin.cases ?_ (fun x => ?_) i
    · exact part_size θ k dv
    · exact part_place θ k _ x
  refine ⟨part_cont θ k cu, c1 cu cu', fun i j => ?_, s1 d, fun i j => ?_⟩
  · refine Fin.cases ?_ (fun x => ?_) i
    · exact c1 cu' c j
    · exact (c1 cu cu' j).const_smul (mark θ k x)
  · refine Fin.cases ?_ (fun x => ?_) i
    · exact s1 d' j
    · exact fun q => (s1 d j q).const_smul (mark θ k x)

/-- One bound for a term and all its slopes. -/
theorem part_le' (θ : ℝ) (k : Fin n → ℤ) {u u' u'' : ℝ → W} {q : Fin (n + 1) → ℝ} {C : ℝ} (h : pace θ k ^ 2 * ‖u (q 0)‖ ≤ C) (h' : pace θ k * ‖u' (q 0)‖ ≤ C) (h'' : ‖u'' (q 0)‖ ≤ C) :
    ‖part θ k u q‖ ≤ C ∧ (∀ i, ‖part₁ θ k u u' i q‖ ≤ C) ∧ ∀ i j, ‖part₂ θ k u u' u'' i j q‖ ≤ C := by
  have ω1 := pace_one θ k
  have ω0 : 0 ≤ pace θ k := by linarith
  have a0 := norm_nonneg (u (q 0))
  have a1 := norm_nonneg (u' (q 0))
  have e0 : ‖u (q 0)‖ ≤ C := (le_mul_of_one_le_left a0 (one_le_pow₀ ω1)).trans h
  have e1 : ‖u' (q 0)‖ ≤ C := (le_mul_of_one_le_left a1 ω1).trans h'
  have e2 : pace θ k * ‖u (q 0)‖ ≤ C := (by nlinarith [mul_nonneg ω0 a0] : pace θ k * ‖u (q 0)‖ ≤ pace θ k ^ 2 * ‖u (q 0)‖).trans h
  have m : ∀ x (v : W) {D : ℝ}, pace θ k * ‖v‖ ≤ D → ‖mark θ k x • v‖ ≤ D := fun x v D hv => by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (mark_le θ k x) (norm_nonneg v)).trans hv
  refine ⟨by rwa [part_norm], fun i => ?_, fun i j => ?_⟩
  · refine Fin.cases ?_ (fun x => ?_) i
    · show ‖part θ k u' q‖ ≤ C; rwa [part_norm]
    · exact m x _ (by rwa [part_norm])
  · refine Fin.cases ?_ (fun x => ?_) i
    · refine Fin.cases ?_ (fun y => ?_) j
      · show ‖part θ k u'' q‖ ≤ C; rwa [part_norm]
      · exact m y _ (by rwa [part_norm])
    · refine Fin.cases ?_ (fun y => ?_) j
      · exact m x _ (by show pace θ k * ‖part θ k u' q‖ ≤ C; rwa [part_norm])
      · refine m x _ ?_
        have := mul_le_mul_of_nonneg_left (m y (part θ k u q) le_rfl) ω0
        rw [part_norm] at this
        exact this.trans (by rw [← mul_assoc, ← sq]; exact h)

/-- **Each term solves its equation.** -/
theorem part_eq (θ : ℝ) (k : Fin n → ℤ) {u u' r : ℝ → W} (q : Fin (n + 1) → ℝ) :
    ∑ x : Fin n, part₂ θ k u u' (fun a => -(pace θ k ^ 2 • u a) - r a) x.succ x.succ q - part₂ θ k u u' (fun a => -(pace θ k ^ 2 • u a) - r a) 0 0 q = part θ k u q + part θ k r q := by
  have e : ∀ x : Fin n, part₂ θ k u u' (fun a => -(pace θ k ^ 2 • u a) - r a) x.succ x.succ q = (mark θ k x * mark θ k x) • part θ k u q := fun x => by
    rw [← smul_smul]; rfl
  have e0 : part₂ θ k u u' (fun a => -(pace θ k ^ 2 • u a) - r a) 0 0 q = tone θ k (tail q) • (-(pace θ k ^ 2 • u (q 0)) - r (q 0)) := rfl
  rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_smul, mark_sq, e0, part, part, ← Complex.coe_smul (pace θ k ^ 2)]
  push_cast
  module
end

section
variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The field values of a joined point. -/
@[simp] theorem tail_join (a : ℝ) (f : Fin n → ℝ) : tail (join a f) = f := rfl

/-- The potential that belongs to the tones `b`. -/
noncomputable def whole (θ : ℝ) (b : (Fin n → ℤ) → ℝ → W →L[ℂ] W) (q : Fin (n + 1) → ℝ) : W →L[ℂ] W := ∑' k, tone θ k (tail q) • b k (q 0)

variable {θ a₀ c : ℝ} {w β : (Fin n → ℤ) → ℝ} {b : (Fin n → ℤ) → ℝ → W →L[ℂ] W} {x y : (Fin n → ℤ) → W}

/-- The terms have a sum. -/
theorem whole_sum [CompleteSpace W] (T : Tones w (pace θ) β b x y c) (q : Fin (n + 1) → ℝ) : Summable fun k => tone θ k (tail q) • b k (q 0) := by
  have : Summable β := Summable.of_nonneg_of_le T.β0 (fun k => le_mul_of_one_le_left (T.β0 k) (T.w1 k)) T.sumb
  exact this.of_norm_bounded fun k => by rw [norm_smul, tone_norm, one_mul]; exact T.le k _

/-- The bounds of all pairs of tones can be added up. -/
theorem pairs (T : Tones w (pace θ) β b x y c) (j : ℕ) : Summable fun p : (Fin n → ℤ) × (Fin n → ℤ) => β (p.1 - p.2) * most β x y j p.2 := by
  have sβ : Summable β := Summable.of_nonneg_of_le T.β0 (fun k => le_mul_of_one_le_left (T.β0 k) (T.w1 k)) T.sumb
  exact (shear (Fin n → ℤ)).summable_iff.mpr (Summable.mul_of_nonneg sβ (most_start T j) T.β0 (most_nonneg T j))

/-- One tone of the other factor. -/
theorem product_one [CompleteSpace W] (T : Tones w (pace θ) β b x y c) (q : Fin (n + 1) → ℝ) (l : Fin n → ℤ) (v : W) :
    ∑' k, tone θ k (tail q) • b (k - l) (q 0) v = whole θ b q (tone θ l (tail q) • v) := by
  have e := (whole_sum T q).hasSum.mapL ((ContinuousLinearMap.apply ℂ W) (tone θ l (tail q) • v))
  have e' := ((Equiv.subRight l).hasSum_iff.mpr e).tsum_eq
  refine Eq.trans (tsum_congr fun k => ?_) e'
  show _ = tone θ (k - l) (tail q) • b (k - l) (q 0) (tone θ l (tail q) • v)
  rw [map_smul, smul_smul, ← tone_add, sub_add_cancel]

/-- **The tones of a product.** -/
theorem product [CompleteSpace W] (T : Tones w (pace θ) β b x y c) (j : ℕ) (u : (Fin n → ℤ) → ℝ → W) (q : Fin (n + 1) → ℝ) (C : ℝ) (le : ∀ k, ‖u k (q 0)‖ ≤ most β x y j k * C) :
    ∑' k, part θ k (pull b u k) q = whole θ b q (∑' k, part θ k (u k) q) := by
  have su : Summable fun k => part θ k (u k) q := ((most_start T j).mul_right C).of_norm_bounded fun k => by rw [part_norm]; exact le k
  have SS : Summable fun p : (Fin n → ℤ) × (Fin n → ℤ) => tone θ p.1 (tail q) • b (p.1 - p.2) (q 0) (u p.2 (q 0)) := ((pairs T j).mul_right C).of_norm_bounded fun p => by
    rw [norm_smul, tone_norm, one_mul, mul_assoc]
    exact ((b _ _).le_opNorm _).trans (mul_le_mul (T.le _ _) (le _) (norm_nonneg _) (T.β0 _))
  have l : ∀ k, part θ k (pull b u k) q = ∑' l, tone θ k (tail q) • b (k - l) (q 0) (u l (q 0)) := fun k => by
    rw [part, pull, tsum_const_smul'']
  have ex := Summable.tsum_comm (f := fun k l => tone θ k (tail q) • b (k - l) (q 0) (u l (q 0))) SS
  have mt := (whole θ b q).map_tsum su
  rw [tsum_congr l, mt, ← ex]
  exact tsum_congr fun l => product_one T q l (u l (q 0))

section
variable (θ a₀ b x y)
/-- The terms of the solution: one for each step `p.1` and each tone `p.2`. -/
noncomputable def term (p : ℕ × (Fin n → ℤ)) : (Fin (n + 1) → ℝ) → W := part θ p.2 (iter (pace θ) b a₀ x y p.1 p.2)
noncomputable def term₁ (i : Fin (n + 1)) (p : ℕ × (Fin n → ℤ)) : (Fin (n + 1) → ℝ) → W := part₁ θ p.2 (iter (pace θ) b a₀ x y p.1 p.2) (iter₁ (pace θ) b a₀ x y p.1 p.2) i
noncomputable def term₂ (i j : Fin (n + 1)) (p : ℕ × (Fin n → ℤ)) : (Fin (n + 1) → ℝ) → W :=
  part₂ θ p.2 (iter (pace θ) b a₀ x y p.1 p.2) (iter₁ (pace θ) b a₀ x y p.1 p.2) (fun a => -(pace θ p.2 ^ 2 • iter (pace θ) b a₀ x y p.1 p.2 a) - src (pace θ) b a₀ x y p.1 p.2 a) i j
end

variable [CompleteSpace W]

theorem term_two (T : Tones w (pace θ) β b x y c) (p : ℕ × (Fin n → ℤ)) : Two (term θ a₀ b x y p) (fun i => term₁ θ a₀ b x y i p) fun i j => term₂ θ a₀ b x y i j p :=
  part_two θ p.2 (((iter_le T p.1 p.2).1.const_smul _).neg.sub (src_cont T p.1 p.2)) (iter_slope T p.1 p.2) (iter_slope₁ T p.1 p.2)

/-- **On each bounded set all terms and their slopes have bounds that can be added up.** -/
theorem term_bounds (T : Tones w (pace θ) β b x y c) (ρ : ℝ) : ∃ u : ℕ × (Fin n → ℤ) → ℝ, Summable u ∧ ∀ p q, ‖q‖ ≤ ρ → ‖term θ a₀ b x y p q‖ ≤ u p ∧ (∀ i, ‖term₁ θ a₀ b x y i p q‖ ≤ u p) ∧ ∀ i j, ‖term₂ θ a₀ b x y i j p q‖ ≤ u p := by
  obtain ⟨A, hA⟩ : ∃ A, A = |ρ| + |a₀| + 1 := ⟨_, rfl⟩
  have A1 : 1 ≤ A := by rw [hA]; linarith [abs_nonneg ρ, abs_nonneg a₀]
  refine ⟨_, top_sum T (by linarith : 0 ≤ A), fun p q hq => ?_⟩
  have near : |q 0 - a₀| ≤ A := by
    have h0 : |q 0| ≤ ‖q‖ := norm_le_pi_norm q 0
    have := abs_sub (q 0) a₀
    rw [hA]
    linarith [le_abs_self ρ]
  have h1 := iter_top T near p.1 p.2
  have h2 := src_top T A1 near p.1 p.2
  have h0 := top_nonneg T (by linarith : 0 ≤ A) p
  refine part_le' θ p.2 (h1.trans (by show top _ β x y A p / 2 ≤ _; linarith)) (iter₁_top T near p.1 p.2) ?_
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := add_le_add h1 h2
  rwa [add_halves] at this

omit [InnerProductSpace ℂ W] in
/-- The sum over all terms, first over the tones and then over the steps. -/
theorem by_steps {g : ℕ × (Fin n → ℤ) → W} (s : Summable g) : ∑' p, g p = ∑' k, g (0, k) + ∑' j, ∑' k, g (j + 1, k) := by
  have s4 := s.prod
  rw [s.tsum_prod]
  exact s4.tsum_eq_zero_add

/-- **The sum of all sources is the product of the potential with the solution.** -/
theorem sources (T : Tones w (pace θ) β b x y c) (q : Fin (n + 1) → ℝ) (s : Summable fun p => term θ a₀ b x y p q) (s' : Summable fun p : ℕ × (Fin n → ℤ) => part θ p.2 (src (pace θ) b a₀ x y p.1 p.2) q) :
    ∑' p : ℕ × (Fin n → ℤ), part θ p.2 (src (pace θ) b a₀ x y p.1 p.2) q = whole θ b q (∑' p, term θ a₀ b x y p q) := by
  have row : ∀ j, ∑' k, part θ k (src (pace θ) b a₀ x y (j + 1) k) q = whole θ b q (∑' k, term θ a₀ b x y (j, k) q) := fun j =>
    product T j (iter (pace θ) b a₀ x y j) q _ fun k => (iter_le T j k).2 (q 0)
  have z : ∑' k, part θ k (src (pace θ) b a₀ x y 0 k) q = 0 := by simp [src, part]
  have s5 := s.prod
  have mt := (whole θ b q).map_tsum s5
  rw [by_steps s', s.tsum_prod, mt]
  dsimp only
  rw [z, zero_add]
  exact tsum_congr row

omit [CompleteSpace W] in
/-- **Each term of the equation.** -/
theorem term_eq (q : Fin (n + 1) → ℝ) (p : ℕ × (Fin n → ℤ)) : ∑ i : Fin n, term₂ θ a₀ b x y i.succ i.succ p q - term₂ θ a₀ b x y 0 0 p q = term θ a₀ b x y p q + part θ p.2 (src (pace θ) b a₀ x y p.1 p.2) q :=
  part_eq θ p.2 q

/-- The equation for the sum of all terms. -/
theorem sum_eq (T : Tones w (pace θ) β b x y c) (q : Fin (n + 1) → ℝ) (s : Summable fun p => term θ a₀ b x y p q) (s₂ : ∀ i j, Summable fun p => term₂ θ a₀ b x y i j p q) :
    ∑ i : Fin n, ∑' p, term₂ θ a₀ b x y i.succ i.succ p q - ∑' p, term₂ θ a₀ b x y 0 0 p q = ∑' p, term θ a₀ b x y p q + whole θ b q (∑' p, term θ a₀ b x y p q) := by
  have s1 : Summable fun p => ∑ i : Fin n, term₂ θ a₀ b x y i.succ i.succ p q := summable_sum fun i _ => s₂ i.succ i.succ
  have s3 : Summable fun p : ℕ × (Fin n → ℤ) => part θ p.2 (src (pace θ) b a₀ x y p.1 p.2) q := by
    refine ((s1.sub (s₂ 0 0)).sub s).congr fun p => ?_
    rw [term_eq, add_sub_cancel_left]
  have e1 := Summable.tsum_finsetSum (s := Finset.univ) fun (i : Fin n) _ => s₂ i.succ i.succ
  have e2 := s1.tsum_sub (s₂ 0 0)
  rw [← e1, ← e2, tsum_congr (term_eq q), s.tsum_add s3, sources T q s s3]

/-- The start. -/
theorem sum_start (f : Fin n → ℝ) (s : Summable fun p => term θ a₀ b x y p (join a₀ f)) : ∑' p, term θ a₀ b x y p (join a₀ f) = ∑' k, tone θ k f • x k := by
  rw [by_steps s]
  have z : ∀ j k, term θ a₀ b x y (j + 1, k) (join a₀ f) = 0 := fun j k => by simp [term, part, iter, wave]
  simp only [z, tsum_zero, add_zero]
  exact tsum_congr fun k => by simp [term, part, iter, free]

/-- The slope at the start. -/
theorem sum_start₁ (f : Fin n → ℝ) (s : Summable fun p => term₁ θ a₀ b x y 0 p (join a₀ f)) : ∑' p, term₁ θ a₀ b x y 0 p (join a₀ f) = ∑' k, tone θ k f • y k := by
  rw [by_steps s]
  have z : ∀ j k, term₁ θ a₀ b x y 0 (j + 1, k) (join a₀ f) = 0 := fun j k => by simp [term₁, part₁, part, iter₁, wave₁]
  simp only [z, tsum_zero, add_zero]
  exact tsum_congr fun k => by simp [term₁, part₁, part, iter₁, free₁]

/-- **The equation with a potential and a start that are sums of plane waves has a solution.** The potential `1 + whole θ b` is a sum of the tones `b k a`, which can depend on the size `a`. The bounds of the tones, times a weight that is at least the square of the speed of the tone, can be added up. -/
theorem waves (T : Tones w (pace θ) β b x y c) (a₀ : ℝ) : ∃ Ψ Ψ₁ Ψ₂, Two Ψ Ψ₁ Ψ₂ ∧ (∀ q, ∑ i : Fin n, Ψ₂ i.succ i.succ q - Ψ₂ 0 0 q = Ψ q + whole θ b q (Ψ q)) ∧
    (∀ f, Ψ (join a₀ f) = ∑' k, tone θ k f • x k) ∧ ∀ f, Ψ₁ 0 (join a₀ f) = ∑' k, tone θ k f • y k := by
  have t := term_two (a₀ := a₀) T
  have B := term_bounds (a₀ := a₀) T
  have b0 : Bounds (term θ a₀ b x y) := fun ρ => (B ρ).imp fun u h => ⟨h.1, fun p q hq => (h.2 p q hq).1⟩
  have b1 : ∀ i, Bounds (term₁ θ a₀ b x y i) := fun i ρ => (B ρ).imp fun u h => ⟨h.1, fun p q hq => (h.2 p q hq).2.1 i⟩
  have b2 : ∀ i j, Bounds (term₂ θ a₀ b x y i j) := fun i j ρ => (B ρ).imp fun u h => ⟨h.1, fun p q hq => (h.2 p q hq).2.2 i j⟩
  have sum : ∀ g : ℕ × (Fin n → ℤ) → (Fin (n + 1) → ℝ) → W, Bounds g → ∀ q, Summable fun p => g p q := fun g h q => by
    obtain ⟨u, su, hu⟩ := h ‖q‖
    exact su.of_norm_bounded fun p => hu p q le_rfl
  refine ⟨fun q => ∑' p, term θ a₀ b x y p q, fun i q => ∑' p, term₁ θ a₀ b x y i p q, fun i j q => ∑' p, term₂ θ a₀ b x y i j p q,
    ⟨sum_cont (fun p => (t p).cont) b0, fun i => sum_cont (fun p => (t p).cont₁ i) (b1 i), fun i j => sum_cont (fun p => (t p).cont₂ i j) (b2 i j), fun i => sum_slopes b0 (b1 i) fun p => (t p).slope i, fun i j => sum_slopes (b1 i) (b2 i j) fun p => (t p).slope₁ i j⟩, fun q => ?_, fun f => ?_, fun f => ?_⟩
  · exact sum_eq T q (sum _ b0 q) fun i j => sum _ (b2 i j) q
  · exact sum_start f (sum _ b0 _)
  · exact sum_start₁ f (sum _ (b1 0) _)
end

#print axioms sum_limit
#print axioms sum_cont
#print axioms sum_slopes
#print axioms grown_up
#print axioms grown
#print axioms sum_line
#print axioms sin_line
#print axioms cos_line
#print axioms wave_slope
#print axioms wave_slope₁
#print axioms part_le
#print axioms wave_le
#print axioms wave₁_le
#print axioms free_slope
#print axioms free_slope₁
#print axioms free_le
#print axioms free₁_le
#print axioms spread
#print axioms Tones.β0
#print axioms Tones.w0
#print axioms most_nonneg
#print axioms most_sum
#print axioms most_row
#print axioms most_start
#print axioms pull_le
#print axioms iter_le
#print axioms src_cont
#print axioms iter_slope
#print axioms iter_slope₁
#print axioms power_le
#print axioms power_less
#print axioms iter_top
#print axioms src_top
#print axioms iter₁_top
#print axioms top_nonneg
#print axioms top_sum
#print axioms tone_cont
#print axioms tone_norm
#print axioms tone_add
#print axioms tone_slope
#print axioms pace_sq
#print axioms pace_one
#print axioms mark_le
#print axioms mark_sq
#print axioms tail_cont
#print axioms part_cont
#print axioms part_norm
#print axioms part_size
#print axioms part_place
#print axioms part_two
#print axioms part_le'
#print axioms part_eq
#print axioms tail_join
#print axioms whole_sum
#print axioms pairs
#print axioms product_one
#print axioms product
#print axioms term_two
#print axioms term_bounds
#print axioms by_steps
#print axioms sources
#print axioms term_eq
#print axioms sum_eq
#print axioms sum_start
#print axioms sum_start₁
#print axioms waves
end Fieldwaves
