import Kasner
import Mathlib.Analysis.Calculus.MeanValue

/- Paths of states given by functions. If a function changes smoothly at every place, and stays in a bounded region for a while, the state changes smoothly too. -/
namespace Tracks
open Kasner MeasureTheory Filter Metric
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- A state that is one up to the distance `R`. -/
noncomputable def flat (μ : Measure X) (R : ℝ) : State μ := ⟨fun x => ((max 0 (min 1 (R + 1 - ‖x‖)) : ℝ) : ℂ), by fun_prop, HasCompactSupport.intro (isCompact_closedBall 0 (R + 1)) fun x hx => by
  rw [mem_closedBall, dist_zero_right, not_le] at hx
  rw [max_eq_left ((min_le_right _ _).trans (by linarith)), Complex.ofReal_zero]⟩

omit [BorelSpace X] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] in
theorem flat_at {R : ℝ} {x : X} (h : ‖x‖ ≤ R) : flat μ R x = 1 := by
  show ((max 0 (min 1 (R + 1 - ‖x‖)) : ℝ) : ℂ) = 1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one, Complex.ofReal_one]

/-- A state that is small everywhere, and zero beyond the distance `R`, is small. -/
theorem small {x : State μ} {R c : ℝ} (c0 : 0 ≤ c) (h : ∀ p, ‖x p‖ ≤ c) (out : ∀ p, R < ‖p‖ → x p = 0) : ‖x‖ ≤ c * ‖flat μ R‖ := bound c0 fun p => by
  rcases le_or_gt ‖p‖ R with q | q
  · rw [flat_at q, norm_one, mul_one]; exact h p
  · rw [out p q, norm_zero]; positivity

/-- **A path of states.** Let `F t` change at every place with the rate `F' t`, continuous in place and time, and let it be zero beyond some distance for a while. Then the states change with this rate. -/
theorem path {F F' : ℝ → X → ℂ} {u : ℝ → State μ} {v : State μ} {a t₀ R r : ℝ} (ha : a < t₀) (hu : ∀ t, a < t → ∀ x, u t x = F t x) (hv : ∀ x, v x = F' t₀ x) (d : ∀ t, a < t → ∀ x, HasDerivAt (fun t => F t x) (F' t x) t)
    (c : ContinuousOn (fun q : ℝ × X => F' q.1 q.2) (Set.Ioi a ×ˢ Set.univ)) (r0 : 0 < r) (out : ∀ t, |t - t₀| < r → ∀ x, R < ‖x‖ → F t x = 0) : HasDerivAt u v t₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε e
  set N := ‖flat μ R‖
  have N0 : 0 ≤ N := norm_nonneg _
  let η := ε / (N + 1)
  have η0 : 0 < η := by positivity
  let q := min ((t₀ - a) / 2) (r / 2)
  have q0 : 0 < q := lt_min (by linarith) (by linarith)
  have qa : q ≤ (t₀ - a) / 2 := min_le_left _ _
  have qr : q ≤ r / 2 := min_le_right _ _
  have K : IsCompact (closedBall t₀ q ×ˢ closedBall (0 : X) R) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have uc := K.uniformContinuousOn_of_continuous (c.mono fun p hp => ⟨by
    have := hp.1; rw [mem_closedBall, Real.dist_eq] at this
    have := (abs_le.mp this).1
    show a < p.1; linarith, trivial⟩)
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp uc η η0
  filter_upwards [Metric.ball_mem_nhds t₀ (lt_min δ0 q0)] with t ht
  rw [mem_ball, Real.dist_eq] at ht
  have tδ := ht.trans_le (min_le_left _ _)
  have tq := ht.trans_le (min_le_right _ _)
  have near : ∀ s ∈ Set.uIcc t₀ t, |s - t₀| ≤ |t - t₀| := fun s hs => Set.abs_sub_left_of_mem_uIcc hs
  have ta : a < t := by have := (abs_lt.mp tq).1; linarith
  have pt : ∀ x, ‖(u t - u t₀ - (t - t₀) • v) x‖ ≤ η * |t - t₀| := fun x => by
    show ‖u t x - u t₀ x - ((t - t₀ : ℝ) : ℂ) * v x‖ ≤ _
    rw [hu t ta, hu t₀ ha, hv]
    rcases le_or_gt ‖x‖ R with h | h
    · have m := (convex_uIcc t₀ t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => F s x - ((s - t₀ : ℝ) : ℂ) * F' t₀ x) (f' := fun s => F' s x - F' t₀ x) (C := η) (fun s hs => by
        have hs := near s hs
        have sa : a < s := by have := (abs_le.mp hs).1; have := (abs_lt.mp tq).1; have := (abs_lt.mp tq).2; have := neg_abs_le (t - t₀); linarith
        have l : HasDerivAt (fun s : ℝ => ((s - t₀ : ℝ) : ℂ) * F' t₀ x) (F' t₀ x) s := by simpa using (((hasDerivAt_id s).sub_const t₀).ofReal_comp).mul_const (F' t₀ x)
        exact ((d s sa x).sub l).hasDerivWithinAt) (fun s hs => by
        have hs := near s hs
        have := hδ (s, x) ⟨by rw [mem_closedBall, Real.dist_eq]; exact hs.trans tq.le, by rwa [mem_closedBall, dist_zero_right]⟩ (t₀, x) ⟨mem_closedBall_self q0.le, by rwa [mem_closedBall, dist_zero_right]⟩ (by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]; exact hs.trans_lt tδ)
        rw [dist_eq_norm] at this; exact this.le) Set.left_mem_uIcc Set.right_mem_uIcc
      rw [Real.norm_eq_abs] at m
      refine le_trans (le_of_eq ?_) m
      congr 1; simp; ring
    · have z : ∀ s, |s - t₀| < r → F s x = 0 := fun s hs => out s hs x h
      have z' : F' t₀ x = 0 := (d t₀ ha x).unique ((hasDerivAt_const t₀ (0 : ℂ)).congr_of_eventuallyEq (by
        filter_upwards [Metric.ball_mem_nhds t₀ r0] with s hs
        exact z s (by rwa [mem_ball, Real.dist_eq] at hs)))
      rw [z t (by linarith), z t₀ (by rw [sub_self, abs_zero]; exact r0), z', mul_zero, sub_zero, sub_zero, norm_zero]; positivity
  have s := small (R := R) (by positivity) pt fun x h => by
    show u t x - u t₀ x - ((t - t₀ : ℝ) : ℂ) * v x = 0
    have z' : F' t₀ x = 0 := (d t₀ ha x).unique ((hasDerivAt_const t₀ (0 : ℂ)).congr_of_eventuallyEq (by
        filter_upwards [Metric.ball_mem_nhds t₀ r0] with s hs
        exact out s (by rwa [mem_ball, Real.dist_eq] at hs) x h))
    rw [hu t ta, hu t₀ ha, hv, z', out t (by linarith) x h, out t₀ (by rw [sub_self, abs_zero]; exact r0) x h]; ring
  refine s.trans ?_
  rw [Real.norm_eq_abs]
  have : η * N ≤ ε := by
    show ε / (N + 1) * N ≤ ε
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  calc η * |t - t₀| * ‖flat μ R‖ = η * N * |t - t₀| := by ring
    _ ≤ ε * |t - t₀| := mul_le_mul_of_nonneg_right this (abs_nonneg _)

#print axioms small
#print axioms path
end Tracks
