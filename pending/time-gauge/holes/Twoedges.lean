import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/- **The wave equation with values in a Hilbert space has exactly one solution for data on two edges.**

The equation is `∂_s ∂_c Ψ = - V Ψ`. The values of `Ψ` lie in a complex Hilbert space `W`, or in any complete normed space over the complex numbers. `V s c` is a bounded operator on `W` that depends continuously on `s` and `c`, in the norm of operators. `Ψ` is given on the edge `c = c₀`, as `f s`. The slope `u = ∂_c Ψ` is given on the edge `s = 0`, as `v c`. Both are continuous and otherwise free.

On the whole plane there is exactly one solution (`exactly_one`). Existence is `there_is`, uniqueness is `only_one_plane`. On a rectangle `0 ≤ s ≤ S`, `c₀ ≤ c ≤ c₁` two solutions with the same data agree, and for this `V` has to be continuous only on the rectangle and the equation has to hold only inside (`only_one`).

The use of this. In `Insidehole` the inside of a black hole with a content obeys an equation of this form. `s` counts how far the sphere has shrunk, `c = a ^ 2 * b`, and `V = κ (κ - h)`, where `h` is the energy of the content.

The way of the proof. The equation is the same as `Ψ s c = f s + ∫_{c₀}^c v - ∫_{c₀}^c ∫_0^s V Ψ`. Start with the first two parts and put the result into the last part again and again (`term`). If `‖V‖ ≤ K` in a box with the half-width `R`, then the part with the number `n` is at most `M (K R) ^ n |s| ^ n / n!` there. So the sum converges evenly in every box, and sum and integral can be exchanged. The same bound holds for the difference of two solutions with every `n`, so the difference is zero.

What this does not show. `V` is bounded for each `s` and `c`, so energies without an upper bound are not included. Nothing is said about how `Ψ` behaves for large `c`. -/
namespace Twoedges
open MeasureTheory Filter Topology Set
open scoped Nat Interval

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- **The equation with its data, on the whole plane.** `u` is the slope of `Ψ` in `c`, and the slope of `u` in `s` is `- V Ψ`. `Ψ` is `f` on the edge `c = c₀`, and `u` is `v` on the edge `s = 0`. Both are continuous in `s` and `c` together. -/
structure Wave (V : ℝ → ℝ → W →L[ℂ] W) (c₀ : ℝ) (f v : ℝ → W) (Ψ u : ℝ → ℝ → W) : Prop where
  whole : Continuous fun p : ℝ × ℝ => Ψ p.1 p.2
  slope : Continuous fun p : ℝ × ℝ => u p.1 p.2
  along : ∀ s c, HasDerivAt (Ψ s) (u s c) c
  inward : ∀ s c, HasDerivAt (fun s => u s c) (-(V s c (Ψ s c))) s
  first : ∀ s, Ψ s c₀ = f s
  second : ∀ c, u 0 c = v c

/-- **The equation with its data, on a rectangle.** `Ψ` and `u` are continuous on the closed rectangle, the edges included. The slope in `c` is asked for `0 ≤ s ≤ S` and `c₀ < c < c₁`, the slope in `s` only inside, for `0 < s < S` and `c₀ < c < c₁`. -/
structure WaveOn (V : ℝ → ℝ → W →L[ℂ] W) (S c₀ c₁ : ℝ) (f v : ℝ → W) (Ψ u : ℝ → ℝ → W) : Prop where
  whole : ContinuousOn (fun p : ℝ × ℝ => Ψ p.1 p.2) (Icc 0 S ×ˢ Icc c₀ c₁)
  slope : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc 0 S ×ˢ Icc c₀ c₁)
  along : ∀ s ∈ Icc 0 S, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (Ψ s) (u s c) c
  inward : ∀ s ∈ Ioo 0 S, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (fun s => u s c) (-(V s c (Ψ s c))) s
  first : ∀ s ∈ Icc 0 S, Ψ s c₀ = f s
  second : ∀ c ∈ Icc c₀ c₁, u 0 c = v c

/-- A solution on the whole plane is a solution on each rectangle that starts at the two edges. -/
theorem on_part {V : ℝ → ℝ → W →L[ℂ] W} {c₀ : ℝ} {f v : ℝ → W} {Ψ u : ℝ → ℝ → W}
    (w : Wave V c₀ f v Ψ u) (S c₁ : ℝ) : WaveOn V S c₀ c₁ f v Ψ u :=
  ⟨w.whole.continuousOn, w.slope.continuousOn, fun s _ c _ => w.along s c,
    fun s _ c _ => w.inward s c, fun s _ => w.first s, fun c _ => w.second c⟩

/-! ### Bounds -/

/-- If `g x` is at most `D x ^ n / n!` for almost all `x` between `0` and `s ≥ 0`, then its integral is at most `D s ^ (n + 1) / (n + 1)!`. -/
theorem grow_right {g : ℝ → W} {D : ℝ} {n : ℕ} {s : ℝ} (s0 : 0 ≤ s)
    (h : ∀ᵐ x : ℝ, x ∈ Ioc 0 s → ‖g x‖ ≤ D * (|x| ^ n / n !)) :
    ‖∫ x in (0 : ℝ)..s, g x‖ ≤ D * (|s| ^ (n + 1) / (n + 1)!) := by
  have c : Continuous fun x : ℝ => D * (x ^ n / n !) := by fun_prop
  have i : ∫ x in (0 : ℝ)..s, D * (x ^ n / n !) = D * (s ^ (n + 1) / (n + 1)!) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => D * (x ^ (n + 1) / (n + 1)!)) _ (c.intervalIntegrable _ _)]
    · simp
    · intro x _
      refine (((hasDerivAt_pow (n + 1) x).div_const _).const_mul D).congr_deriv ?_
      rw [Nat.factorial_succ]
      have : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have : ((n : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
  rw [abs_of_nonneg s0, ← i]
  refine intervalIntegral.norm_integral_le_of_norm_le s0 (h.mono fun x k hx => ?_)
    (c.intervalIntegrable _ _)
  simpa [abs_of_pos hx.1] using k hx

/-- The same for `s` of any sign. -/
theorem grow {g : ℝ → W} {D : ℝ} {n : ℕ} {s : ℝ}
    (h : ∀ x ∈ Ι 0 s, ‖g x‖ ≤ D * (|x| ^ n / n !)) :
    ‖∫ x in (0 : ℝ)..s, g x‖ ≤ D * (|s| ^ (n + 1) / (n + 1)!) := by
  rcases le_total 0 s with s0 | s0
  · exact grow_right s0 (Eventually.of_forall (by rwa [uIoc_of_le s0] at h))
  · have e : ∫ x in (0 : ℝ)..(-s), g (-x) = -∫ x in (0 : ℝ)..s, g x := by
      rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero, intervalIntegral.integral_symm]
    have k : ∀ᵐ x : ℝ, x ∈ Ioc 0 (-s) → ‖g (-x)‖ ≤ D * (|x| ^ n / n !) := by
      filter_upwards [(measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := -s)))] with x ne hx
      have := h (-x) (by
        rw [uIoc_of_ge s0]
        exact ⟨by have := lt_of_le_of_ne hx.2 ne; linarith, by linarith [hx.1]⟩)
      simpa using this
    have := grow_right (by linarith) k
    rwa [e, norm_neg, abs_neg] at this

/-- One integration over `s` with the operator `V` inside makes the power higher by one and multiplies the bound by `K`. -/
theorem step {V : ℝ → ℝ → W →L[ℂ] W} {g : ℝ → W} {c K D s : ℝ} {n : ℕ} (K0 : 0 ≤ K)
    (hV : ∀ x ∈ Ι 0 s, ‖V x c‖ ≤ K) (h : ∀ x ∈ Ι 0 s, ‖g x‖ ≤ D * (|x| ^ n / n !)) :
    ‖-∫ x in (0 : ℝ)..s, V x c (g x)‖ ≤ K * D * (|s| ^ (n + 1) / (n + 1)!) := by
  rw [norm_neg]
  refine grow fun x hx => ?_
  rw [mul_assoc]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hV x hx) (h x hx) (norm_nonneg _) K0)

/-- The bounds `D q ^ n |s| ^ n / n!` tend to zero. -/
theorem dies (D q : ℝ) (s : ℝ) : Tendsto (fun n : ℕ => D * q ^ n * (|s| ^ n / n !)) atTop (𝓝 0) := by
  have := (Real.summable_pow_div_factorial (q * |s|)).tendsto_atTop_zero.const_mul D
  rw [mul_zero] at this
  refine this.congr fun n => ?_
  rw [mul_pow]
  ring

/-- **With zero data only zero is a solution.** `δ` is the integral of `μ` over `c`, and `μ` is minus the integral of `V δ` over `s`. If `V` and `δ` are bounded on `I × J`, then `δ` is zero there. With each point, `I` and `J` contain the way from `0` or `c₀` to this point. -/
theorem nothing {V : ℝ → ℝ → W →L[ℂ] W} {δ μ : ℝ → ℝ → W} {I J : Set ℝ} {c₀ K L M : ℝ}
    (hI : ∀ s ∈ I, Ι 0 s ⊆ I) (hJ : ∀ c ∈ J, Ι c₀ c ⊆ J) (hL : ∀ c ∈ J, |c - c₀| ≤ L)
    (K0 : 0 ≤ K) (M0 : 0 ≤ M)
    (hV : ∀ s ∈ I, ∀ c ∈ J, ‖V s c‖ ≤ K) (hM : ∀ s ∈ I, ∀ c ∈ J, ‖δ s c‖ ≤ M)
    (e₁ : ∀ s ∈ I, ∀ c ∈ J, δ s c = ∫ y in c₀..c, μ s y)
    (e₂ : ∀ s ∈ I, ∀ c ∈ J, μ s c = -∫ x in (0 : ℝ)..s, V x c (δ x c)) :
    ∀ s ∈ I, ∀ c ∈ J, δ s c = 0 := by
  have b : ∀ n : ℕ, ∀ s ∈ I, ∀ c ∈ J, ‖δ s c‖ ≤ M * (K * L) ^ n * (|s| ^ n / n !) := by
    intro n
    induction n with
    | zero => intro s hs c hc; simpa using hM s hs c hc
    | succ n ih =>
      intro s hs c hc
      have L0 : 0 ≤ L := (abs_nonneg _).trans (hL c hc)
      have m : ∀ y ∈ Ι c₀ c, ‖μ s y‖ ≤
          K * (M * (K * L) ^ n) * (|s| ^ (n + 1) / (n + 1)!) := fun y hy => by
        rw [e₂ s hs y (hJ c hc hy)]
        exact step K0 (fun x hx => hV x (hI s hs hx) y (hJ c hc hy))
          (fun x hx => ih x (hI s hs hx) y (hJ c hc hy))
      rw [e₁ s hs c hc]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const m).trans ?_
      refine (mul_le_mul_of_nonneg_left (hL c hc) (by positivity)).trans (le_of_eq ?_)
      ring
  intro s hs c hc
  exact norm_le_zero_iff.1 (ge_of_tendsto' (dies M (K * L) s) fun n => b n s hs c hc)

/-! ### The solution as a sum -/

/-- The parts of the solution. The first one comes from the data alone, and each further one from the part before. -/
noncomputable def term (V : ℝ → ℝ → W →L[ℂ] W) (c₀ : ℝ) (f v : ℝ → W) : ℕ → ℝ → ℝ → W
  | 0 => fun s c => f s + ∫ y in c₀..c, v y
  | n + 1 => fun s c => ∫ y in c₀..c, -∫ x in (0 : ℝ)..s, V x y (term V c₀ f v n x y)

/-- The change of the slope since `s = 0` that the state `Ψ` causes. -/
noncomputable def push (V : ℝ → ℝ → W →L[ℂ] W) (Ψ : ℝ → ℝ → W) (s c : ℝ) : W :=
  -∫ x in (0 : ℝ)..s, V x c (Ψ x c)

/-- `push` of a continuous state is continuous. -/
theorem push_cont {V : ℝ → ℝ → W →L[ℂ] W} (hV : Continuous fun p : ℝ × ℝ => V p.1 p.2)
    {Ψ : ℝ → ℝ → W} (h : Continuous fun p : ℝ × ℝ => Ψ p.1 p.2) :
    Continuous fun p : ℝ × ℝ => push V Ψ p.1 p.2 := by
  unfold push
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ) x => V x p.2 (Ψ x p.2)) ?_ continuous_fst).neg
  have a : Continuous fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.2) := by fun_prop
  exact (hV.comp a).clm_apply (h.comp a)

omit [NormedSpace ℂ W] in
/-- A function that is continuous in both numbers is continuous in the second one. -/
theorem row_cont {g : ℝ → ℝ → W} (h : Continuous fun p : ℝ × ℝ => g p.1 p.2) (s : ℝ) :
    Continuous (g s) := h.comp (Continuous.prodMk_right s)

/-- The integral over `c` of a continuous function is continuous in both numbers. -/
theorem sum_cont {u : ℝ → ℝ → W} (h : Continuous fun p : ℝ × ℝ => u p.1 p.2) (c₀ : ℝ) :
    Continuous fun p : ℝ × ℝ => ∫ y in c₀..p.2, u p.1 y := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ) y => u p.1 y) ?_ continuous_snd
  have a : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2) := by fun_prop
  exact h.comp a

/-- Each part of the solution is continuous. -/
theorem term_cont {V : ℝ → ℝ → W →L[ℂ] W} (hV : Continuous fun p : ℝ × ℝ => V p.1 p.2)
    (c₀ : ℝ) {f v : ℝ → W} (hf : Continuous f) (hv : Continuous v) (n : ℕ) :
    Continuous fun p : ℝ × ℝ => term V c₀ f v n p.1 p.2 := by
  induction n with
  | zero =>
    have a : Continuous fun p : ℝ × ℝ => ∫ y in c₀..p.2, v y :=
      sum_cont (u := fun _ y => v y) (hv.comp continuous_snd) c₀
    exact (hf.comp continuous_fst).add a
  | succ n ih => exact sum_cont (push_cont hV ih) c₀

/-- A point between `a` and `s` is not further from `a` than `s` is. -/
theorem near {a x s R : ℝ} (hx : x ∈ Ι a s) (hs : |s - a| ≤ R) : |x - a| ≤ R :=
  (abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hx)).trans hs

/-- A continuous function is bounded on a box. -/
theorem bounded {E : Type*} [NormedAddCommGroup E] {g : ℝ × ℝ → E} (hg : Continuous g)
    (c₀ R : ℝ) : ∃ K, 0 ≤ K ∧ ∀ s c, |s| ≤ R → |c - c₀| ≤ R → ‖g (s, c)‖ ≤ K := by
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_Icc (a := c₀ - R) (b := c₀ + R))).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun s c hs hc => (hK (s, c) ⟨?_, ?_⟩).trans (le_max_left _ _)⟩
  · exact abs_le.1 hs
  · have := abs_le.1 hc
    exact ⟨by linarith, by linarith⟩

/-- **In each box the parts have bounds whose sum is finite.** The same bounds hold after `V` and after `push`. -/
theorem small {V : ℝ → ℝ → W →L[ℂ] W} (hV : Continuous fun p : ℝ × ℝ => V p.1 p.2)
    (c₀ : ℝ) {f v : ℝ → W} (hf : Continuous f) (hv : Continuous v) {R : ℝ} (R0 : 0 ≤ R) :
    ∃ a : ℕ → ℝ, Summable a ∧ ∀ n s c, |s| ≤ R → |c - c₀| ≤ R →
      ‖term V c₀ f v n s c‖ ≤ a n ∧ ‖V s c (term V c₀ f v n s c)‖ ≤ a n ∧
        ‖push V (term V c₀ f v n) s c‖ ≤ a n := by
  obtain ⟨K, K0, hK⟩ := bounded hV c₀ R
  obtain ⟨M, M0, hM⟩ := bounded (term_cont hV c₀ hf hv 0) c₀ R
  have p : ∀ n s c, |s| ≤ R → |c - c₀| ≤ R →
      (∀ s c, |s| ≤ R → |c - c₀| ≤ R →
        ‖term V c₀ f v n s c‖ ≤ M * (K * R) ^ n * (|s| ^ n / n !)) →
      ‖push V (term V c₀ f v n) s c‖ ≤
        K * (M * (K * R) ^ n) * (|s| ^ (n + 1) / (n + 1)!) := by
    intro n s c hs hc h
    have r : ∀ x ∈ Ι 0 s, |x| ≤ R := fun x hx => by
      simpa using near hx (by simpa using hs)
    exact step K0 (fun x hx => hK x c (r x hx) hc) fun x hx => h x c (r x hx) hc
  have b : ∀ n s c, |s| ≤ R → |c - c₀| ≤ R →
      ‖term V c₀ f v n s c‖ ≤ M * (K * R) ^ n * (|s| ^ n / n !) := by
    intro n
    induction n with
    | zero => intro s c hs hc; simpa using hM s c hs hc
    | succ n ih =>
      intro s c hs hc
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy =>
        p n s y hs (near hy hc) ih).trans ?_
      refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans (le_of_eq ?_)
      ring
  have q : ∀ n s, |s| ≤ R → M * (K * R) ^ n * (|s| ^ n / n !) ≤ M * ((K * R * R) ^ n / n !) := by
    intro n s hs
    have : |s| ^ n ≤ R ^ n := pow_le_pow_left₀ (abs_nonneg _) hs n
    calc M * (K * R) ^ n * (|s| ^ n / n !) ≤ M * (K * R) ^ n * (R ^ n / n !) := by gcongr
      _ = _ := by rw [mul_pow (K * R)]; ring
  refine ⟨fun n => (M + K * M + K * M * R) * ((K * R * R) ^ n / n !),
    (Real.summable_pow_div_factorial _).mul_left _, fun n s c hs hc => ?_⟩
  have t0 : 0 ≤ (K * R * R) ^ n / n ! := by positivity
  have l := (b n s c hs hc).trans (q n s hs)
  have l₂ : ‖V s c (term V c₀ f v n s c)‖ ≤ K * (M * ((K * R * R) ^ n / n !)) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hK s c hs hc) l (norm_nonneg _) K0)
  have l₃ : ‖push V (term V c₀ f v n) s c‖ ≤ K * (M * ((K * R * R) ^ n / n !)) * R := by
    unfold push
    rw [norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := K * (M * ((K * R * R) ^ n / n !))) fun x hx => ?_).trans ?_
    · have r : |x| ≤ R := by simpa using near hx (by simpa using hs)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hK x c r hc) ((b n x c r hc).trans (q n x r)) (norm_nonneg _) K0)
    · rw [sub_zero]
      gcongr
  have a₁ : 0 ≤ M * ((K * R * R) ^ n / n !) := by positivity
  have a₂ : 0 ≤ K * (M * ((K * R * R) ^ n / n !)) := by positivity
  have a₃ : 0 ≤ K * (M * ((K * R * R) ^ n / n !)) * R := by positivity
  refine ⟨l.trans ?_, l₂.trans ?_, l₃.trans ?_⟩ <;> nlinarith

/-- Sum and integral can be exchanged if the parts have bounds whose sum is finite. -/
theorem swap [CompleteSpace W] {g : ℕ → ℝ → W} {a : ℕ → ℝ} {p q : ℝ} (hg : ∀ n, Continuous (g n))
    (ha : Summable a) (h : ∀ n, ∀ x ∈ Ι p q, ‖g n x‖ ≤ a n) :
    HasSum (fun n => ∫ x in p..q, g n x) (∫ x in p..q, ∑' n, g n x) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => a n)
    (fun n => (hg n).aestronglyMeasurable) (fun n => Eventually.of_forall (h n))
    (Eventually.of_forall fun _ _ => ha) (by simp) (Eventually.of_forall fun x hx => ?_)
  exact (Summable.of_norm_bounded ha fun n => h n x hx).hasSum

/-- The sum of all parts. This is the solution. -/
noncomputable def total (V : ℝ → ℝ → W →L[ℂ] W) (c₀ : ℝ) (f v : ℝ → W) (s c : ℝ) : W :=
  ∑' n, term V c₀ f v n s c

/-- The sum of all parts is continuous. -/
theorem total_cont [CompleteSpace W] {V : ℝ → ℝ → W →L[ℂ] W}
    (hV : Continuous fun p : ℝ × ℝ => V p.1 p.2) (c₀ : ℝ) {f v : ℝ → W}
    (hf : Continuous f) (hv : Continuous v) :
    Continuous fun p : ℝ × ℝ => total V c₀ f v p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, c⟩
  obtain ⟨R, hR⟩ : ∃ R, R = max |s| |c - c₀| + 1 := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; positivity
  obtain ⟨a, as, ha⟩ := small hV c₀ hf hv R0
  have o : IsOpen {p : ℝ × ℝ | |p.1| < R ∧ |p.2 - c₀| < R} :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)
  refine (continuousOn_tsum (fun n => (term_cont hV c₀ hf hv n).continuousOn) as
    (fun n p hp => (ha n p.1 p.2 (le_of_lt hp.1) (le_of_lt hp.2)).1)).continuousAt
    (o.mem_nhds ⟨?_, ?_⟩)
  · rw [hR]; exact (le_max_left _ _).trans_lt (lt_add_one _)
  · rw [hR]; exact (le_max_right _ _).trans_lt (lt_add_one _)

/-- `push` of the sum is the sum of `push` of the parts. -/
theorem push_sum [CompleteSpace W] {V : ℝ → ℝ → W →L[ℂ] W}
    (hV : Continuous fun p : ℝ × ℝ => V p.1 p.2) (c₀ : ℝ) {f v : ℝ → W}
    (hf : Continuous f) (hv : Continuous v) (s c : ℝ) :
    HasSum (fun n => push V (term V c₀ f v n) s c) (push V (total V c₀ f v) s c) := by
  obtain ⟨R, hR⟩ : ∃ R, R = max |s| |c - c₀| := ⟨_, rfl⟩
  have hs : |s| ≤ R := by rw [hR]; exact le_max_left _ _
  have hc : |c - c₀| ≤ R := by rw [hR]; exact le_max_right _ _
  obtain ⟨a, as, ha⟩ := small hV c₀ hf hv ((abs_nonneg _).trans hs)
  have r : ∀ x ∈ Ι 0 s, |x| ≤ R := fun x hx => by
    simpa using near hx (by simpa using hs)
  have g : ∀ n, Continuous fun x => V x c (term V c₀ f v n x c) := fun n =>
    (hV.comp (Continuous.prodMk_left c)).clm_apply
      ((term_cont hV c₀ hf hv n).comp (Continuous.prodMk_left c))
  have h := (swap g as fun n x hx => (ha n x c (r x hx) hc).2.1).neg
  have e : ∫ x in (0 : ℝ)..s, V x c (total V c₀ f v x c) =
      ∫ x in (0 : ℝ)..s, ∑' n, V x c (term V c₀ f v n x c) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
    exact (V x c).map_tsum (Summable.of_norm_bounded as fun n => (ha n x c (r x hx) hc).1)
  unfold push
  rw [e]
  exact h

/-- The sum of all parts obeys the equation in the form with integrals. -/
theorem total_eq [CompleteSpace W] {V : ℝ → ℝ → W →L[ℂ] W}
    (hV : Continuous fun p : ℝ × ℝ => V p.1 p.2) (c₀ : ℝ) {f v : ℝ → W}
    (hf : Continuous f) (hv : Continuous v) (s c : ℝ) :
    total V c₀ f v s c = f s + ∫ y in c₀..c, (v y + push V (total V c₀ f v) s y) := by
  obtain ⟨R, hR⟩ : ∃ R, R = max |s| |c - c₀| := ⟨_, rfl⟩
  have hs : |s| ≤ R := by rw [hR]; exact le_max_left _ _
  have hc : |c - c₀| ≤ R := by rw [hR]; exact le_max_right _ _
  obtain ⟨a, as, ha⟩ := small hV c₀ hf hv ((abs_nonneg _).trans hs)
  have g : ∀ n, Continuous fun y => push V (term V c₀ f v n) s y := by
    intro n
    have w : Continuous fun p : ℝ × ℝ => push V (term V c₀ f v n) p.1 p.2 :=
      push_cont hV (term_cont hV c₀ hf hv n)
    exact row_cont (g := push V (term V c₀ f v n)) w s
  have b : ∀ n, ∀ y ∈ Ι c₀ c, ‖push V (term V c₀ f v n) s y‖ ≤ a n :=
    fun n y hy => (ha n s y hs (near hy hc)).2.2
  have h : HasSum (fun n => ∫ y in c₀..c, push V (term V c₀ f v n) s y)
      (∫ y in c₀..c, ∑' n, push V (term V c₀ f v n) s y) := swap g as b
  have e : (fun y => ∑' n, push V (term V c₀ f v n) s y) =
      fun y => push V (total V c₀ f v) s y :=
    funext fun y => (push_sum hV c₀ hf hv s y).tsum_eq
  rw [e] at h
  have h' : ∑' n, term V c₀ f v (n + 1) s c = ∫ y in c₀..c, push V (total V c₀ f v) s y :=
    h.tsum_eq
  have k : Summable fun n => term V c₀ f v n s c :=
    Summable.of_norm_bounded as fun n => (ha n s c hs hc).1
  have w : Continuous fun p : ℝ × ℝ => push V (total V c₀ f v) p.1 p.2 :=
    push_cont hV (total_cont hV c₀ hf hv)
  have i : IntervalIntegrable (fun y => push V (total V c₀ f v) s y) volume c₀ c :=
    (row_cont (g := push V (total V c₀ f v)) w s).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hv.intervalIntegrable _ _) i, ← h', ← add_assoc]
  have z := k.tsum_eq_zero_add
  rw [term] at z
  exact z

/-- **There is a solution on the whole plane, for all continuous data on the two edges.** With `on_part` it is also a solution on each rectangle. -/
theorem there_is [CompleteSpace W] {V : ℝ → ℝ → W →L[ℂ] W}
    (hV : Continuous fun p : ℝ × ℝ => V p.1 p.2) (c₀ : ℝ) {f v : ℝ → W}
    (hf : Continuous f) (hv : Continuous v) :
    ∃ Ψ u : ℝ → ℝ → W, Wave V c₀ f v Ψ u := by
  have whole := total_cont hV c₀ hf hv
  have slope : Continuous fun p : ℝ × ℝ => v p.2 + push V (total V c₀ f v) p.1 p.2 :=
    (hv.comp continuous_snd).add (push_cont hV whole)
  refine ⟨total V c₀ f v, fun s c => v c + push V (total V c₀ f v) s c, whole, slope,
    fun s c => ?_, fun s c => ?_, fun s => ?_, fun c => ?_⟩
  · have g : Continuous fun y => v y + push V (total V c₀ f v) s y :=
      slope.comp (Continuous.prodMk_right s)
    rw [show total V c₀ f v s = _ from funext (total_eq hV c₀ hf hv s)]
    exact (g.integral_hasStrictDerivAt c₀ c).hasDerivAt.const_add (f s)
  · have g : Continuous fun x => V x c (total V c₀ f v x c) :=
      (hV.comp (Continuous.prodMk_left c)).clm_apply (whole.comp (Continuous.prodMk_left c))
    exact (g.integral_hasStrictDerivAt 0 s).hasDerivAt.neg.const_add (v c)
  · simp [total_eq hV c₀ hf hv s c₀]
  · simp [push]

/-- **On a rectangle there is at most one solution.** `V` has to be continuous only on the closed rectangle. The slopes `u` agree as well if the rectangle has a width. Without a width there is no inside, and nothing ties the slope to the equation. -/
theorem only_one [CompleteSpace W] {V : ℝ → ℝ → W →L[ℂ] W} {S c₀ c₁ : ℝ}
    (hV : ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2) (Icc 0 S ×ˢ Icc c₀ c₁))
    {f v : ℝ → W} {Ψ u Ψ' u' : ℝ → ℝ → W}
    (w : WaveOn V S c₀ c₁ f v Ψ u) (w' : WaveOn V S c₀ c₁ f v Ψ' u') :
    ∀ s ∈ Icc 0 S, ∀ c ∈ Icc c₀ c₁, Ψ s c = Ψ' s c ∧ (c₀ < c₁ → u s c = u' s c) := by
  have row : ∀ {E : Type _} [TopologicalSpace E] {g : ℝ × ℝ → E},
      ContinuousOn g (Icc 0 S ×ˢ Icc c₀ c₁) → ∀ s ∈ Icc 0 S,
      ContinuousOn (fun c => g (s, c)) (Icc c₀ c₁) := fun h s hs =>
    h.comp (Continuous.prodMk_right s).continuousOn fun c hc => ⟨hs, hc⟩
  have col : ∀ {E : Type _} [TopologicalSpace E] {g : ℝ × ℝ → E},
      ContinuousOn g (Icc 0 S ×ˢ Icc c₀ c₁) → ∀ c ∈ Icc c₀ c₁,
      ContinuousOn (fun s => g (s, c)) (Icc 0 S) := fun h c hc =>
    h.comp (Continuous.prodMk_left c).continuousOn fun s hs => ⟨hs, hc⟩
  have dc := w.whole.sub w'.whole
  have mc := w.slope.sub w'.slope
  have cpt : IsCompact (Icc 0 S ×ˢ Icc c₀ c₁) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hK⟩ := cpt.exists_bound_of_continuousOn hV
  obtain ⟨M, hM⟩ := cpt.exists_bound_of_continuousOn dc
  have e₁ : ∀ s ∈ Icc 0 S, ∀ c ∈ Ioo c₀ c₁,
      Ψ s c - Ψ' s c = ∫ y in c₀..c, (u s y - u' s y) := by
    intro s hs c hc
    have sub : Icc c₀ c ⊆ Icc c₀ c₁ := Icc_subset_Icc_right hc.2.le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun c => Ψ s c - Ψ' s c) hc.1.le
      ((row dc s hs).mono sub)
      (fun y hy => (w.along s hs y ⟨hy.1, hy.2.trans hc.2⟩).sub
        (w'.along s hs y ⟨hy.1, hy.2.trans hc.2⟩))
      (((row mc s hs).mono sub).intervalIntegrable_of_Icc hc.1.le)]
    simp [w.first s hs, w'.first s hs]
  have e₂ : ∀ s ∈ Icc 0 S, ∀ c ∈ Ioo c₀ c₁,
      u s c - u' s c = -∫ x in (0 : ℝ)..s, V x c (Ψ x c - Ψ' x c) := by
    intro s hs c hc
    have hc' := Ioo_subset_Icc_self hc
    have sub : Icc 0 s ⊆ Icc 0 S := Icc_subset_Icc_right hs.2
    have k := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun s => u s c - u' s c) (f' := fun x => -(V x c (Ψ x c - Ψ' x c))) hs.1
      ((col mc c hc').mono sub)
      (fun x hx => ((w.inward x ⟨hx.1, hx.2.trans_le hs.2⟩ c hc).sub
        (w'.inward x ⟨hx.1, hx.2.trans_le hs.2⟩ c hc)).congr_deriv (by simp only [map_sub]; abel))
      ((((col hV c hc').clm_apply (col dc c hc')).neg.mono sub).intervalIntegrable_of_Icc hs.1)
    rw [← intervalIntegral.integral_neg, k]
    simp [w.second c hc', w'.second c hc']
  have z : ∀ s ∈ Icc 0 S, ∀ c ∈ Ioo c₀ c₁, Ψ s c - Ψ' s c = 0 := by
    refine nothing (V := V) (μ := fun s c => u s c - u' s c) (K := max K 0) (M := max M 0)
      (L := c₁ - c₀) ?_ ?_ ?_ (le_max_right _ _) (le_max_right _ _) ?_ ?_ e₁ e₂
    · intro s hs x hx
      rw [uIoc_of_le hs.1] at hx
      exact ⟨hx.1.le, hx.2.trans hs.2⟩
    · intro c hc y hy
      rw [uIoc_of_le hc.1.le] at hy
      exact ⟨hy.1, hy.2.trans_lt hc.2⟩
    · intro c hc
      rw [abs_of_pos (by linarith [hc.1])]
      linarith [hc.2]
    · exact fun s hs c hc => (hK (s, c) ⟨hs, Ioo_subset_Icc_self hc⟩).trans (le_max_left _ _)
    · exact fun s hs c hc => (hM (s, c) ⟨hs, Ioo_subset_Icc_self hc⟩).trans (le_max_left _ _)
  have y : ∀ s ∈ Icc 0 S, ∀ c ∈ Ioo c₀ c₁, u s c - u' s c = 0 := by
    intro s hs c hc
    rw [e₂ s hs c hc, neg_eq_zero]
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le hs.1] at hx
    rw [z x ⟨hx.1.le, hx.2.trans hs.2⟩ c hc, map_zero]
  have ext : ∀ {g : ℝ → W}, c₀ < c₁ → ContinuousOn g (Icc c₀ c₁) → (∀ c ∈ Ioo c₀ c₁, g c = 0) →
      ∀ c ∈ Icc c₀ c₁, g c = 0 := by
    intro g lt hg h c hc
    exact (EqOn.of_subset_closure (g := fun _ => (0 : W)) h hg continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo lt.ne])) hc
  intro s hs c hc
  refine ⟨?_, fun lt => sub_eq_zero.1 (ext lt (row mc s hs) (y s hs) c hc)⟩
  rcases hc.1.eq_or_lt with h | h
  · rw [← h, w.first s hs, w'.first s hs]
  · exact sub_eq_zero.1 (ext (h.trans_le hc.2) (row dc s hs) (z s hs) c hc)

/-- **On the whole plane there is at most one solution.** The state and its slope are both fixed by the data. -/
theorem only_one_plane [CompleteSpace W] {V : ℝ → ℝ → W →L[ℂ] W}
    (hV : Continuous fun p : ℝ × ℝ => V p.1 p.2) {c₀ : ℝ} {f v : ℝ → W} {Ψ u Ψ' u' : ℝ → ℝ → W}
    (w : Wave V c₀ f v Ψ u) (w' : Wave V c₀ f v Ψ' u') : Ψ = Ψ' ∧ u = u' := by
  have dc := w.whole.sub w'.whole
  have mc := w.slope.sub w'.slope
  have e₁ : ∀ s c, Ψ s c - Ψ' s c = ∫ y in c₀..c, (u s y - u' s y) := by
    intro s c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun c => Ψ s c - Ψ' s c)
      (fun y _ => (w.along s y).sub (w'.along s y))
      ((mc.comp (Continuous.prodMk_right s)).intervalIntegrable _ _)]
    simp [w.first s, w'.first s]
  have e₂ : ∀ s c, u s c - u' s c = -∫ x in (0 : ℝ)..s, V x c (Ψ x c - Ψ' x c) := by
    intro s c
    have g : Continuous fun x => -(V x c (Ψ x c - Ψ' x c)) :=
      ((hV.comp (Continuous.prodMk_left c)).clm_apply (dc.comp (Continuous.prodMk_left c))).neg
    have k := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
      (f := fun s => u s c - u' s c) (f' := fun x => -(V x c (Ψ x c - Ψ' x c)))
      (fun x _ => ((w.inward x c).sub (w'.inward x c)).congr_deriv (by simp only [map_sub]; abel))
      (g.intervalIntegrable _ _)
    rw [← intervalIntegral.integral_neg, k]
    simp [w.second c, w'.second c]
  have z : ∀ s c, Ψ s c - Ψ' s c = 0 := by
    intro s c
    obtain ⟨K, K0, hK⟩ := bounded hV c₀ (max |s| |c - c₀|)
    obtain ⟨M, M0, hM⟩ := bounded dc c₀ (max |s| |c - c₀|)
    refine nothing (V := V) (δ := fun s c => Ψ s c - Ψ' s c) (μ := fun s c => u s c - u' s c)
      (I := {x | |x| ≤ max |s| |c - c₀|}) (J := {y | |y - c₀| ≤ max |s| |c - c₀|})
      ?_ ?_ (fun _ h => h) K0 M0 (fun s hs c hc => hK s c hs hc) (fun s hs c hc => hM s c hs hc)
      (fun s _ c _ => e₁ s c) (fun s _ c _ => e₂ s c) s
      (le_max_left |s| |c - c₀|) c (le_max_right |s| |c - c₀|)
    · intro x hx y hy
      have := near (R := max |s| |c - c₀|) hy (by rw [sub_zero]; exact hx)
      rwa [sub_zero] at this
    · exact fun x hx y hy => near hy hx
  refine ⟨funext₂ fun s c => sub_eq_zero.1 (z s c), funext₂ fun s c => sub_eq_zero.1 ?_⟩
  rw [e₂ s c]
  simp [z]

/-- **For all continuous data on the two edges there is exactly one solution on the whole plane.** The pair is the state and its slope in `c`. -/
theorem exactly_one [CompleteSpace W] {V : ℝ → ℝ → W →L[ℂ] W}
    (hV : Continuous fun p : ℝ × ℝ => V p.1 p.2) (c₀ : ℝ) {f v : ℝ → W}
    (hf : Continuous f) (hv : Continuous v) :
    ∃! P : (ℝ → ℝ → W) × (ℝ → ℝ → W), Wave V c₀ f v P.1 P.2 := by
  obtain ⟨Ψ, u, w⟩ := there_is hV c₀ hf hv
  refine ⟨(Ψ, u), w, fun P h => ?_⟩
  have := only_one_plane hV h w
  exact Prod.ext this.1 this.2

#print axioms on_part
#print axioms grow_right
#print axioms grow
#print axioms step
#print axioms dies
#print axioms nothing
#print axioms push_cont
#print axioms row_cont
#print axioms sum_cont
#print axioms term_cont
#print axioms near
#print axioms bounded
#print axioms small
#print axioms swap
#print axioms total_cont
#print axioms push_sum
#print axioms total_eq
#print axioms there_is
#print axioms only_one
#print axioms only_one_plane
#print axioms exactly_one
end Twoedges
