import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Baire.CompleteMetrizable

/- A law that changes from moment to moment: `y' = A t y`, where `A t` is bounded for each `t` and `A t u` is continuous in `t` for each `u`. There is a solution for all times, with any value at any time. It is the
   sum of the series in which the law acts once, twice, and so on. -/
namespace Solve
open MeasureTheory intervalIntegral Set Filter
open scoped Topology Interval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {A : ℝ → X →L[ℝ] X}

/-- Laws that are bounded on each state have a common bound (Banach and Steinhaus). -/
theorem common {ι : Type*} {g : ι → X →L[ℝ] X} (h : ∀ x, ∃ C, ∀ i, ‖g i x‖ ≤ C) : ∃ M, ∀ i, ‖g i‖ ≤ M := by
  let F : ℕ → Set X := fun N => {x | ∀ i, ‖g i x‖ ≤ N}
  have closed : ∀ N, IsClosed (F N) := fun N => by
    have : F N = ⋂ i, {x | ‖g i x‖ ≤ N} := by ext x; simp [F]
    rw [this]; exact isClosed_iInter fun i => isClosed_le (g i).continuous.norm continuous_const
  have all : ⋃ N, F N = univ := eq_univ_of_forall fun x => by
    obtain ⟨C, hC⟩ := h x
    obtain ⟨N, hN⟩ := exists_nat_ge C
    exact mem_iUnion.mpr ⟨N, fun i => (hC i).trans hN⟩
  obtain ⟨N, x, hx⟩ := nonempty_interior_of_iUnion_of_closed closed all
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  refine ⟨(N + N) / (r / 2), fun i => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_⟩
  by_cases y0 : y = 0
  · simp [y0]
  have ny : 0 < ‖y‖ := norm_pos_iff.mpr y0
  let s := r / 2 / ‖y‖
  have s0 : 0 < s := by positivity
  have near : ∀ z ∈ Metric.ball x r, ‖g i z‖ ≤ N := fun z hz => interior_subset (hr hz) i
  have b := near (x + s • y) (by rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos s0, div_mul_cancel₀ _ ny.ne']; linarith)
  have c := near x (Metric.mem_ball_self r0)
  have d : s * ‖g i y‖ ≤ N + N := by
    calc s * ‖g i y‖ = ‖g i (x + s • y) - g i x‖ := by rw [map_add, add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos s0]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add b c)
  have e : ‖g i y‖ ≤ (N + N) / s := by rw [le_div_iff₀ s0]; linarith
  refine e.trans (le_of_eq ?_)
  simp only [s]; field_simp

/-- On a bounded stretch of time the laws have a common bound. -/
theorem bounded (cont : ∀ u, Continuous fun t => A t u) (T : ℝ) : ∃ M, 0 ≤ M ∧ ∀ t, |t| ≤ T → ‖A t‖ ≤ M := by
  obtain ⟨M, hM⟩ := common (g := fun t : Icc (-T) T => A t) fun u => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn (cont u).continuousOn
    exact ⟨C, fun t => hC t t.2⟩
  exact ⟨max M 0, le_max_right _ _, fun t ht => (hM ⟨t, abs_le.mp ht⟩).trans (le_max_left _ _)⟩

theorem along (cont : ∀ u, Continuous fun t => A t u) {x : ℝ → X} (hx : Continuous x) : Continuous fun t => A t (x t) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨M, M0, hM⟩ := bounded cont (|t| + 1)
  have near : ∀ᶠ s in 𝓝 t, |s| ≤ |t| + 1 := by
    have : Continuous fun s : ℝ => |s| := continuous_abs
    exact (this.tendsto t).eventually (Iic_mem_nhds (by linarith))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have b : Tendsto (fun s => M * ‖x s - x t‖ + ‖A s (x t) - A t (x t)‖) (𝓝 t) (𝓝 0) := by
    have a := (tendsto_iff_norm_sub_tendsto_zero.mp (hx.tendsto t)).const_mul M
    have c := tendsto_iff_norm_sub_tendsto_zero.mp ((cont (x t)).tendsto t)
    simpa using a.add c
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ b
  filter_upwards [near] with s hs
  calc ‖A s (x s) - A t (x t)‖ = ‖A s (x s - x t) + (A s (x t) - A t (x t))‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖A s (x s - x t)‖ + ‖A s (x t) - A t (x t)‖ := norm_add_le _ _
    _ ≤ M * ‖x s - x t‖ + ‖A s (x t) - A t (x t)‖ := by gcongr; exact (A s).le_of_opNorm_le (hM s hs) _

/-- The law acts `n` times. -/
noncomputable def term (A : ℝ → X →L[ℝ] X) (u : X) : ℕ → ℝ → X
  | 0 => fun _ => u
  | n + 1 => fun t => ∫ s in (0 : ℝ)..t, A s (term A u n s)

theorem term_cont (cont : ∀ u, Continuous fun t => A t u) (u : X) (n : ℕ) : Continuous (term A u n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact continuous_primitive (fun _ _ => (along cont ih).intervalIntegrable _ _) 0

theorem term_deriv (cont : ∀ u, Continuous fun t => A t u) (u : X) (n : ℕ) (t : ℝ) : HasDerivAt (term A u (n + 1)) (A t (term A u n t)) t := by
  have c := along cont (term_cont cont u n)
  exact integral_hasDerivAt_right (c.intervalIntegrable _ _) c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

omit [CompleteSpace X] in
theorem term_neg (u : X) (n : ℕ) : ∀ t, term A u n (-t) = term (fun s => -A (-s)) u n t := by
  induction n with
  | zero => intro t; rfl
  | succ n ih =>
    intro t
    show ∫ s in (0 : ℝ)..-t, A s (term A u n s) = ∫ s in (0 : ℝ)..t, (-A (-s)) (term (fun s => -A (-s)) u n s)
    have : (fun s => (-A (-s)) (term (fun s => -A (-s)) u n s)) = fun s => -(fun r => A r (term A u n r)) (-s) := funext fun s => by
      simp only [ContinuousLinearMap.neg_apply, ← ih]
    rw [this, intervalIntegral.integral_neg, integral_comp_neg (fun r => A r (term A u n r)), neg_zero, integral_symm]

theorem term_le_pos (cont : ∀ u, Continuous fun t => A t u) (u : X) {T M : ℝ} (M0 : 0 ≤ M) (hM : ∀ t, |t| ≤ T → ‖A t‖ ≤ M) (n : ℕ) : ∀ t ∈ Icc 0 T, ‖term A u n t‖ ≤ (M * t) ^ n / n.factorial * ‖u‖ := by
  induction n with
  | zero => intro t _; simp [term]
  | succ n ih =>
    have dB : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (M * t) ^ (n + 1) / (n + 1).factorial * ‖u‖) (M * ((M * t) ^ n / n.factorial * ‖u‖)) t := fun t => by
      have a : HasDerivAt (fun t : ℝ => M * t) M t := by simpa using (hasDerivAt_id t).const_mul M
      refine (((a.pow (n + 1)).div_const _).mul_const ‖u‖).congr_deriv ?_
      rw [Nat.factorial_succ]; push_cast; field_simp
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := term A u (n + 1)) (f' := fun t => A t (term A u n t)) (term_cont cont u (n + 1)).continuousOn (fun t _ => (term_deriv cont u n t).hasDerivWithinAt) ?_ dB fun t ht => ?_
    · simp [term]
    · have : |t| ≤ T := by rw [abs_of_nonneg ht.1]; exact ht.2.le
      exact ((A t).le_of_opNorm_le (hM t this) _).trans (mul_le_mul_of_nonneg_left (ih t ⟨ht.1, ht.2.le⟩) M0)

theorem term_le (cont : ∀ u, Continuous fun t => A t u) (u : X) {T M : ℝ} (M0 : 0 ≤ M) (hM : ∀ t, |t| ≤ T → ‖A t‖ ≤ M) (n : ℕ) (t : ℝ) (ht : |t| ≤ T) : ‖term A u n t‖ ≤ (M * T) ^ n / n.factorial * ‖u‖ := by
  have T0 := (abs_nonneg t).trans ht
  have up : ∀ s, 0 ≤ s → s ≤ T → (M * s) ^ n / n.factorial * ‖u‖ ≤ (M * T) ^ n / n.factorial * ‖u‖ := fun s s0 hs => by gcongr
  rcases le_total 0 t with h | h
  · have := (abs_le.mp ht).2
    exact (term_le_pos cont u M0 hM n t ⟨h, this⟩).trans (up t h this)
  · have h' : 0 ≤ -t := by linarith
    have hT : -t ≤ T := by linarith [(abs_le.mp ht).1]
    have := term_le_pos (A := fun s => -A (-s)) (fun u => ((cont u).comp continuous_neg).neg) u M0 (fun s hs => by rw [norm_neg]; exact hM _ (by rwa [abs_neg])) n (-t) ⟨h', hT⟩
    rw [← term_neg, neg_neg] at this
    exact this.trans (up _ h' hT)

/-- **A changing law has a history for each state.** -/
theorem exists_start (cont : ∀ u, Continuous fun t => A t u) (u : X) : ∃ y : ℝ → X, y 0 = u ∧ ∀ t, HasDerivAt y (A t (y t)) t := by
  let y : ℝ → X := fun t => ∑' n, term A u n t
  have big : ∀ T M : ℝ, Summable fun n : ℕ => (M * T) ^ n / n.factorial * ‖u‖ := fun T M => (Real.summable_pow_div_factorial (M * T)).mul_right ‖u‖
  have sm : ∀ t, Summable fun n => term A u n t := fun t => by
    obtain ⟨M, M0, hM⟩ := bounded cont |t|
    exact Summable.of_norm_bounded (big |t| M) fun n => term_le cont u M0 hM n t le_rfl
  have cy : Continuous y := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨M, M0, hM⟩ := bounded cont (|t| + 1)
    have : ContinuousOn y {s | |s| ≤ |t| + 1} := continuousOn_tsum (fun n => (term_cont cont u n).continuousOn) (big (|t| + 1) M) fun n s hs => term_le cont u M0 hM n s hs
    exact this.continuousAt ((continuous_abs.tendsto t).eventually (Iic_mem_nhds (by linarith)))
  have eq : ∀ t, y t = u + ∫ s in (0 : ℝ)..t, A s (y s) := fun t => by
    obtain ⟨M, M0, hM⟩ := bounded cont |t|
    have inside : ∀ s ∈ Ι (0 : ℝ) t, |s| ≤ |t| := fun s hs => by
      rcases le_total 0 t with h | h
      · rw [uIoc_of_le h] at hs; rw [abs_of_pos hs.1, abs_of_nonneg h]; exact hs.2
      · rw [uIoc_of_ge h] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h]; linarith [hs.1]
    have h := hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := t) (F := fun n s => A s (term A u n s)) (f := fun s => A s (y s)) (fun n _ => M * ((M * |t|) ^ n / n.factorial * ‖u‖))
      (fun n => (along cont (term_cont cont u n)).aestronglyMeasurable) (fun n => Eventually.of_forall fun s hs => ((A s).le_of_opNorm_le (hM s (inside s hs)) _).trans (mul_le_mul_of_nonneg_left (term_le cont u M0 hM n s (inside s hs)) M0))
      (Eventually.of_forall fun s _ => (big |t| M).mul_left M) intervalIntegrable_const (Eventually.of_forall fun s _ => (A s).hasSum (sm s).hasSum)
    have e : y t = term A u 0 t + ∑' n, term A u (n + 1) t := (sm t).tsum_eq_zero_add
    rw [e, ← h.tsum_eq]; rfl
  refine ⟨y, by rw [eq, integral_same, add_zero], fun t => ?_⟩
  have c := along cont cy
  have := (integral_hasDerivAt_right (c.intervalIntegrable 0 t) c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).const_add u
  exact this.congr_of_eventuallyEq (Eventually.of_forall eq)

/-- The same with a given state at any time `a`. -/
theorem exists_at (cont : ∀ u, Continuous fun t => A t u) (a : ℝ) (u : X) : ∃ y : ℝ → X, y a = u ∧ ∀ t, HasDerivAt y (A t (y t)) t := by
  obtain ⟨y, y0, hy⟩ := exists_start (A := fun t => A (t + a)) (fun u => (cont u).comp (continuous_id.add continuous_const)) u
  refine ⟨fun t => y (t - a), by simp only [sub_self, y0], fun t => ?_⟩
  have := (hy (t - a)).comp_sub_const t a
  rwa [sub_add_cancel] at this

#print axioms common
#print axioms exists_start
#print axioms exists_at
end Solve
