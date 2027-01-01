import Anyevolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/- **Two different histories of the same law stay apart.**

**What is proved.**
1. `stay_apart`: for a law with smooth coefficients and a ball in the space of places and momenta there is a rate `l`. As long as two histories stay in the ball, the square of their distance at the moment `s` is at least `exp (- l s)` times the square of their distance at the start.
2. `number_ne`: the number in front of a packet that goes along a history does not become zero.

Both follow from `keeps`: a number that falls at most at the rate `l` is at least `exp (- l s)` times its first value.

**What this does not show.** The rate is not computed. The histories can come close to each other, and for long times the bound is small. The distance depends on the variables that are used. -/
namespace Separatehistories
open scoped InnerProductSpace
open Set Topology Function Movingwave Goodwave Historywave Anylaw Anyhistory Anyevolution

variable {ι : Type*} [Fintype ι]

/-- A number that falls at most at the rate `l` is not zero later if it is not zero at the start. -/
theorem keeps {T l : ℝ} {u u' : ℝ → ℝ} (d : ∀ s ∈ Icc 0 T, HasDerivAt u (u' s) s) (h : ∀ s ∈ Icc 0 T, -(l * u s) ≤ u' s) {s : ℝ} (hs : s ∈ Icc 0 T) : Real.exp (-(l * s)) * u 0 ≤ u s := by
  have e : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => Real.exp (l * t) * u t) (Real.exp (l * t) * (l * u t + u' t)) t := fun t ht => by
    have a : HasDerivAt (fun t => Real.exp (l * t)) (Real.exp (l * t) * (l * 1)) t := ((hasDerivAt_id t).const_mul l).exp
    exact (a.mul (d t ht)).congr_deriv (by ring)
  have m : MonotoneOn (fun t => Real.exp (l * t) * u t) (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) (fun t ht => (e t ht).continuousAt.continuousWithinAt) (fun t ht => (e t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(e t (interior_subset ht)).deriv]
    exact mul_nonneg (Real.exp_pos _).le (by linarith [h t (interior_subset ht)])
  have b := m ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1
  simp only [mul_zero, Real.exp_zero, one_mul] at b
  calc _ ≤ Real.exp (-(l * s)) * (Real.exp (l * s) * u s) := mul_le_mul_of_nonneg_left b (Real.exp_pos _).le
    _ = u s := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- A smooth function changes in a ball at most by a number times the distance. -/
theorem slow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {f : E → ℝ} (c : ContDiff ℝ 1 f) (r : ℝ) : ∃ k, 0 ≤ k ∧ ∀ x ∈ Metric.closedBall (0 : E) r, ∀ y ∈ Metric.closedBall (0 : E) r, |f y - f x| ≤ k * ‖y - x‖ := by
  obtain ⟨k, hk⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn (c.continuous_fderiv le_rfl).continuousOn
  refine ⟨max k 0, le_max_right _ _, fun x hx y hy => ?_⟩
  exact (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le (fun z _ => (c.differentiable le_rfl) z) (fun z hz => (hk z hz).trans (le_max_left _ _)) hx hy

/-- The squared distance of two starts is at least the square of the norm. -/
theorem norm_sq_le (x y : ι → ℝ) : ‖(x, y)‖ ^ 2 ≤ far x + far y := by
  have a := pow_le_pow_left₀ (norm_nonneg _) (norm_le_far x) 2
  have b := pow_le_pow_left₀ (norm_nonneg _) (norm_le_far y) 2
  rw [Real.sq_sqrt (far_nonneg _)] at a b
  rw [Prod.norm_def]
  rcases max_choice ‖(x, y).1‖ ‖(x, y).2‖ with h | h <;> rw [h]
  · linarith [far_nonneg y]
  · linarith [far_nonneg x]

variable [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **Two histories of the same law stay apart.** For every law with smooth coefficients and every ball in the space of places and momenta there is a rate `l`. As long as two histories stay in the ball, the square of their distance at the moment `s` is at least `exp (- l s)` times the square of their distance at the start. -/
theorem stay_apart {L : Law ι W} {n : ℕ} (o : L.Smooth n) (r : ℝ) : ∃ l, 0 ≤ l ∧ ∀ (T : ℝ) (q p q' p' : ℝ → ι → ℝ), Motion L T q p → Motion L T q' p' → (∀ s ∈ Icc 0 T, ‖(q s, p s)‖ ≤ r ∧ ‖(q' s, p' s)‖ ≤ r) →
    ∀ s ∈ Icc 0 T, Real.exp (-(l * s)) * (far (q 0 - q' 0) + far (p 0 - p' 0)) ≤ far (q s - q' s) + far (p s - p' s) := by
  have swap : ContDiff ℝ 1 fun z : (ι → ℝ) × (ι → ℝ) => (z.2, z.1) := contDiff_snd.prodMk contDiff_fst
  have c₁ : ∀ i, ContDiff ℝ 1 fun z : (ι → ℝ) × (ι → ℝ) => speed L z.2 z.1 i := fun i => ((speed_both o i).of_le one_le_two).comp swap
  have c₂ : ∀ i, ContDiff ℝ 1 fun z : (ι → ℝ) × (ι → ℝ) => -(1 / 2) * hill (ham L z.2) z.1 i := fun i => contDiff_const.mul ((slope_both (f := ham L) (ham_both o)).clm_apply contDiff_const)
  choose k₁ k₁0 h₁ using fun i => slow (c₁ i) r
  choose k₂ k₂0 h₂ using fun i => slow (c₂ i) r
  obtain ⟨k, hk⟩ : ∃ k, k = ∑ i, (k₁ i + k₂ i) := ⟨_, rfl⟩
  have each : ∀ i, k₁ i ≤ k ∧ k₂ i ≤ k := fun i => by
    have := Finset.single_le_sum (f := fun i => k₁ i + k₂ i) (fun i _ => add_nonneg (k₁0 i) (k₂0 i)) (Finset.mem_univ i)
    simp only [← hk] at this
    exact ⟨by linarith [k₂0 i], by linarith [k₁0 i]⟩
  have k0 : 0 ≤ k := by rw [hk]; exact Finset.sum_nonneg fun i _ => add_nonneg (k₁0 i) (k₂0 i)
  refine ⟨4 * Fintype.card ι * k, by positivity, fun T q p q' p' y y' inside s hs => ?_⟩
  have d : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => far (q s - q' s) + far (p s - p' s))
      (2 * ∑ i, (q s - q' s) i * (speed L (p s) (q s) i - speed L (p' s) (q' s) i) + 2 * ∑ i, (p s - p' s) i * (-(1 / 2) * hill (ham L (p s)) (q s) i - -(1 / 2) * hill (ham L (p' s)) (q' s) i)) s := fun s hs =>
    (far_moves (x := fun s => q s - q' s) fun i => (y.goes s hs i).sub (y'.goes s hs i)).add (far_moves (x := fun s => p s - p' s) fun i => (y.pushed s hs i).sub (y'.pushed s hs i))
  refine keeps d (fun s hs => ?_) hs
  obtain ⟨b, b'⟩ := inside s hs
  obtain ⟨D, hD⟩ : ∃ D, D = far (q s - q' s) + far (p s - p' s) := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; exact add_nonneg (far_nonneg _) (far_nonneg _)
  have nD : ‖(q s, p s) - (q' s, p' s)‖ ≤ √D := Real.le_sqrt_of_sq_le (by rw [hD]; exact norm_sq_le _ _)
  have x₁ : ∀ i, |(q s - q' s) i| ≤ √D := fun i => (one_le _ i).trans (Real.sqrt_le_sqrt (by rw [hD]; linarith [far_nonneg (p s - p' s)]))
  have x₂ : ∀ i, |(p s - p' s) i| ≤ √D := fun i => (one_le _ i).trans (Real.sqrt_le_sqrt (by rw [hD]; linarith [far_nonneg (q s - q' s)]))
  have mb := mem_closedBall_zero_iff.mpr b
  have mb' := mem_closedBall_zero_iff.mpr b'
  have low : ∀ {a c m : ℝ}, |a| ≤ √D → |c| ≤ m * ‖(q s, p s) - (q' s, p' s)‖ → 0 ≤ m → m ≤ k → -(k * D) ≤ a * c := fun {a c m} ha hc m0 mk => by
    have hc' : |c| ≤ k * √D := hc.trans (mul_le_mul mk nD (norm_nonneg _) k0)
    have := mul_le_mul ha hc' (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [← abs_mul, mul_left_comm, Real.mul_self_sqrt D0] at this
    exact (abs_le.mp this).1
  have s₁ : -(Fintype.card ι * (k * D)) ≤ ∑ i, (q s - q' s) i * (speed L (p s) (q s) i - speed L (p' s) (q' s) i) := by
    have := Finset.card_nsmul_le_sum Finset.univ _ _ fun i _ => low (x₁ i) (h₁ i _ mb' _ mb) (k₁0 i) (each i).1
    rw [nsmul_eq_mul, Finset.card_univ] at this
    linarith
  have s₂ : -(Fintype.card ι * (k * D)) ≤ ∑ i, (p s - p' s) i * (-(1 / 2) * hill (ham L (p s)) (q s) i - -(1 / 2) * hill (ham L (p' s)) (q' s) i) := by
    have := Finset.card_nsmul_le_sum Finset.univ _ _ fun i _ => low (x₂ i) (h₂ i _ mb' _ mb) (k₂0 i) (each i).2
    rw [nsmul_eq_mul, Finset.card_univ] at this
    linarith
  rw [← hD]
  linarith

omit [DecidableEq ι] in
/-- The number in front of a packet does not become zero. -/
theorem number_ne {T : ℝ} {c a : ℝ → ℂ} (ca : ContinuousOn a (Icc 0 T)) (d : ∀ s ∈ Icc 0 T, HasDerivAt c (a s * c s) s) (one : c 0 ≠ 0) {s : ℝ} (hs : s ∈ Icc 0 T) : c s ≠ 0 := by
  obtain ⟨m, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn ca
  have e : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => (c s).re ^ 2 + (c s).im ^ 2) (2 * (a s).re * ((c s).re ^ 2 + (c s).im ^ 2)) s := fun s hs => by
    have r := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (d s hs)
    have i := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (d s hs)
    refine ((r.pow 2).add (i.pow 2)).congr_deriv ?_
    simp only [comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.mul_im]
    push_cast
    ring
  have h := keeps (l := 2 * m) e (fun s hs => by
    have := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hm s hs))).1
    have q : 0 ≤ (c s).re ^ 2 + (c s).im ^ 2 := by positivity
    nlinarith) hs
  intro z
  have p : 0 < (c 0).re ^ 2 + (c 0).im ^ 2 := by
    have := Complex.normSq_pos.mpr one
    rw [Complex.normSq_apply] at this
    linarith
  rw [z] at h
  simp only [Complex.zero_re, Complex.zero_im] at h
  have := mul_pos (Real.exp_pos (-(2 * m * s))) p
  linarith

#print axioms keeps
#print axioms slow
#print axioms norm_sq_le
#print axioms stay_apart
#print axioms number_ne
end Separatehistories
