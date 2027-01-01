import Insidehole
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/- **Inside a black hole the size of the sphere is a clock for every content, up to a small error.**

The inside of a black hole has two sizes, the radius `b` of the sphere and the scale `a` along the tube. Let `s` count how far the sphere has shrunk, and let `c = a ^ 2 * b`. `Insidehole` treats contents whose energy depends on `b` only. Here the energy `h s c` may depend on both sizes. This includes bodies at rest in the tube and light that moves. The equation without time is

`∂_s ∂_c Ψ = - κ (κ - h) Ψ`   (`Timeless`),

where `κ` is the length of the tube divided by `2 G`. The state `Ψ s c` belongs to the question for both sizes. There is no time in the equation.

The known black holes are the paths `c = n + s`, and `n` fixes the mass. Let `φ s c` be the state that Schrödinger's equation gives for the content in the black hole that passes through the sizes `s` and `c` (`Story`). Let `Ψ` be the solution of the equation without time that has this state on two edges of a rectangle. Then the sizes `s` and `c` leave the content in the state `φ s c`, up to a factor of length one and an error. The mean square of the error is at most a number divided by `κ (κ - M)` (`in_mean`). It is small at each size of the sphere as well, if `∂_c Ψ` is used in place of `Ψ` (`at_each_size`). The number is written out in `size`. It contains the slopes of `φ`. It contains the energy `h` only as the ratio of its slope to `κ - M`, so it does not grow like an exponential of the energy.

How it is shown. Let `D` be the difference between `Ψ` and the wave made from `φ`. It solves the same equation with a source that does not grow with `κ`. For the squares of `∂_c D` and of `D`, weighted with `κ (κ - h)`, what flows out of the rectangle is at most what the source puts in (`outflow`, `energy`). Because the energy is self-adjoint, the large terms cancel.

What this does not show. Space has only two sizes, and the order of the factors is the simplest one. The energy of the content is bounded and smaller than `κ`. The values on the two edges are put in. That `Ψ` and `φ` exist is shown in `Twoedges`, `Smoothstory` and `Timeinside`. -/
namespace Anyinside
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set OneTime ContinuousLinearMap

/-- Two integrals over a rectangle may change places. -/
theorem swap {f : ℝ → ℝ → ℝ} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) {a b c d : ℝ} (ab : a ≤ b) (cd : c ≤ d) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp only [intervalIntegral.integral_of_le ab, intervalIntegral.integral_of_le cd]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- **What flows out of a rectangle.** `A` has the slope `A'` in `s` and `B` has the slope `B'` in `c`. If the sum of the slopes is at most `R`, then what leaves through the two far edges is at most what enters through the two near ones and the sum of `R`. -/
theorem outflow {A A' B B' R : ℝ → ℝ → ℝ} {T c₀ c₁ : ℝ} (T0 : 0 ≤ T) (c01 : c₀ ≤ c₁)
    (Ac : Continuous fun p : ℝ × ℝ => A p.1 p.2) (Ac' : Continuous fun p : ℝ × ℝ => A' p.1 p.2)
    (Bc : Continuous fun p : ℝ × ℝ => B p.1 p.2) (Bc' : Continuous fun p : ℝ × ℝ => B' p.1 p.2) (Rc : Continuous fun p : ℝ × ℝ => R p.1 p.2)
    (dA : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (fun s => A s c) (A' s c) s) (dB : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (B s) (B' s c) c)
    (le : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, A' s c + B' s c ≤ R s c) :
    (∫ c in c₀..c₁, (A T c - A 0 c)) + ∫ s in (0 : ℝ)..T, (B s c₁ - B s c₀) ≤ ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, R s c := by
  have ro : ∀ {f : ℝ → ℝ → ℝ}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) → ∀ s, Continuous (f s) := fun hf s => hf.comp (by fun_prop : Continuous fun c : ℝ => (s, c))
  have co : ∀ {f : ℝ → ℝ → ℝ}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) → ∀ c, Continuous fun s => f s c := fun hf c => hf.comp (by fun_prop : Continuous fun s : ℝ => (s, c))
  have inn : ∀ {f : ℝ → ℝ → ℝ}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) → Continuous fun s => ∫ c in c₀..c₁, f s c := fun hf => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by exact hf) _ _
  have e1 : ∫ c in c₀..c₁, (A T c - A 0 c) = ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, A' s c := by
    rw [swap Ac' T0 c01, intervalIntegral.integral_of_le c01, intervalIntegral.integral_of_le c01, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun c hc => ?_
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le T0 (co Ac c).continuousOn (fun s hs => dA s hs c hc) ((co Ac' c).intervalIntegrable _ _)).symm
  have e2 : ∫ s in (0 : ℝ)..T, (B s c₁ - B s c₀) = ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, B' s c := by
    rw [intervalIntegral.integral_of_le T0, intervalIntegral.integral_of_le T0, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le c01 (ro Bc s).continuousOn (fun c hc => dB s hs c hc) ((ro Bc' s).intervalIntegrable _ _)).symm
  rw [e1, e2, ← intervalIntegral.integral_add ((inn Ac').intervalIntegrable _ _) ((inn Bc').intervalIntegrable _ _)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo T0 (((inn Ac').add (inn Bc')).intervalIntegrable _ _) ((inn Rc).intervalIntegrable _ _) fun s hs => ?_
  rw [← intervalIntegral.integral_add ((ro Ac' s).intervalIntegrable _ _) ((ro Bc' s).intervalIntegrable _ _)]
  exact intervalIntegral.integral_mono_on_of_le_Ioo c01 (((ro Ac' s).add (ro Bc' s)).intervalIntegrable _ _) ((ro Rc s).intervalIntegrable _ _) fun c hc => le s hs c hc

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

omit [CompleteSpace W] in
theorem slope_square {f : ℝ → W} {f' : W} {s : ℝ} (d : HasDerivAt f f' s) : HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (⟪f s, f'⟫_ℂ).re) s := by
  have b := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (d.inner ℂ d)
  refine (b.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · show ‖f s‖ ^ 2 = (⟪f s, f s⟫_ℂ).re
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  · show (⟪f s, f'⟫_ℂ + ⟪f', f s⟫_ℂ).re = _
    rw [Complex.add_re, ← inner_conj_symm f', Complex.conj_re]
    ring

theorem slope_energy {f : ℝ → W} {f' : W} {V : ℝ → W →L[ℂ] W} {V' : W →L[ℂ] W} {c : ℝ} (d : HasDerivAt f f' c) (v : HasDerivAt V V' c) (self : adjoint (V c) = V c) :
    HasDerivAt (fun c => (⟪f c, V c (f c)⟫_ℂ).re) ((⟪f c, V' (f c)⟫_ℂ).re + 2 * (⟪f', V c (f c)⟫_ℂ).re) c := by
  have q : HasFDerivAt (fun p : (W →L[ℂ] W) × W => p.1 p.2) ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := W) (F := W)).deriv (V c, f c)) (V c, f c) := isBoundedBilinearMap_apply.hasFDerivAt (V c, f c)
  have p : HasDerivAt (fun c => (V c, f c)) (V', f') c := v.prodMk d
  have g : HasDerivAt (fun c => V c (f c)) (V c f' + V' (f c)) c := HasFDerivAt.comp_hasDerivAt (f := fun c => (V c, f c)) (l := fun p : (W →L[ℂ] W) × W => p.1 p.2) c (q.restrictScalars ℝ) p
  have b := Complex.reCLM.hasFDerivAt.comp_hasDerivAt c (d.inner ℂ g)
  refine b.congr_deriv ?_
  show (⟪f c, V c f' + V' (f c)⟫_ℂ + ⟪f', V c (f c)⟫_ℂ).re = _
  have sw : (⟪f c, V c f'⟫_ℂ).re = (⟪f', V c (f c)⟫_ℂ).re := by
    rw [← adjoint_inner_left, self, ← inner_conj_symm, Complex.conj_re]
  rw [inner_add_right, Complex.add_re, Complex.add_re, sw]
  ring

omit [CompleteSpace W] in
/-- The two slopes together are at most the square of the source. -/
theorem absorbs {T μ w : ℝ} (T0 : 0 < T) (w0 : 0 ≤ w) (w1 : w ≤ 1) (V V' : W →L[ℂ] W) (D u ρ : W) (g : (⟪D, V' D⟫_ℂ).re ≤ μ * (⟪D, V D⟫_ℂ).re) :
    (w * (-(1 / T)) * ‖u‖ ^ 2 + w * (2 * (⟪u, -(V D) - ρ⟫_ℂ).re)) + (w * (-(μ * 1)) * (⟪D, V D⟫_ℂ).re + w * ((⟪D, V' D⟫_ℂ).re + 2 * (⟪u, V D⟫_ℂ).re)) ≤ T * ‖ρ‖ ^ 2 := by
  have cs : -(⟪u, ρ⟫_ℂ).re ≤ ‖u‖ * ‖ρ‖ := by
    have := Complex.abs_re_le_norm ⟪u, ρ⟫_ℂ
    have := norm_inner_le_norm (𝕜 := ℂ) u ρ
    have := neg_abs_le (⟪u, ρ⟫_ℂ).re
    linarith
  have sq' : 2 * (‖u‖ * ‖ρ‖) ≤ 1 / T * ‖u‖ ^ 2 + T * ‖ρ‖ ^ 2 := by
    have : 0 ≤ 1 / T * (‖u‖ - T * ‖ρ‖) ^ 2 := by positivity
    have e : 1 / T * (‖u‖ - T * ‖ρ‖) ^ 2 = 1 / T * ‖u‖ ^ 2 - 2 * (‖u‖ * ‖ρ‖) + T * ‖ρ‖ ^ 2 := by
      field_simp
      ring
    linarith
  have r0 : 0 ≤ T * ‖ρ‖ ^ 2 := by positivity
  rw [inner_sub_right, inner_neg_right, Complex.sub_re, Complex.neg_re]
  calc _ = w * (-(1 / T * ‖u‖ ^ 2) + 2 * -(⟪u, ρ⟫_ℂ).re + ((⟪D, V' D⟫_ℂ).re - μ * (⟪D, V D⟫_ℂ).re)) := by ring
    _ ≤ w * (T * ‖ρ‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) w0
    _ ≤ 1 * (T * ‖ρ‖ ^ 2) := mul_le_mul_of_nonneg_right w1 r0
    _ = _ := one_mul _

/-- **A small source makes a small wave.** `D` is zero on the edge `c = c₀` and its slope `u` is zero on the edge `s = 0`. It solves the equation with the energy `V` and the source `ρ`. Then the squares of `u` and of `D` at the two far edges are at most the square of the source, times numbers that depend on `V` only through its relative slope `μ`. -/
theorem energy {T c₀ c₁ μ : ℝ} (T0 : 0 < T) (c01 : c₀ ≤ c₁) (μ0 : 0 ≤ μ) {V V' : ℝ → ℝ → W →L[ℂ] W}
    (Vc : Continuous fun p : ℝ × ℝ => V p.1 p.2) (Vc' : Continuous fun p : ℝ × ℝ => V' p.1 p.2)
    (dV : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (V s) (V' s c) c) (self : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, adjoint (V s c) = V s c)
    (pos : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ∀ x, 0 ≤ (⟪x, V s c x⟫_ℂ).re)
    (grow : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ∀ x, (⟪x, V' s c x⟫_ℂ).re ≤ μ * (⟪x, V s c x⟫_ℂ).re)
    {D u ρ : ℝ → ℝ → W} (Dc : Continuous fun p : ℝ × ℝ => D p.1 p.2) (uc : Continuous fun p : ℝ × ℝ => u p.1 p.2) (ρc : Continuous fun p : ℝ × ℝ => ρ p.1 p.2)
    (dD : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (D s) (u s c) c) (du : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (fun s => u s c) (-(V s c (D s c)) - ρ s c) s)
    (D0 : ∀ s ∈ Icc 0 T, D s c₀ = 0) (u0 : ∀ c ∈ Icc c₀ c₁, u 0 c = 0) :
    (∫ c in c₀..c₁, ‖u T c‖ ^ 2) + ∫ s in (0 : ℝ)..T, (⟪D s c₁, V s c₁ (D s c₁)⟫_ℂ).re ≤ Real.exp (1 + μ * (c₁ - c₀)) * (T * ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖ρ s c‖ ^ 2) := by
  let w : ℝ → ℝ → ℝ := fun s c => Real.exp (-(s / T) - μ * (c - c₀))
  let N : ℝ → ℝ → ℝ := fun s c => (⟪D s c, V s c (D s c)⟫_ℂ).re
  have wc : Continuous fun p : ℝ × ℝ => w p.1 p.2 := by fun_prop
  have VD : Continuous fun p : ℝ × ℝ => V p.1 p.2 (D p.1 p.2) := Vc.clm_apply Dc
  have VD' : Continuous fun p : ℝ × ℝ => V' p.1 p.2 (D p.1 p.2) := Vc'.clm_apply Dc
  have Nc : Continuous fun p : ℝ × ℝ => N p.1 p.2 := Complex.continuous_re.comp (Dc.inner VD)
  have dws : ∀ s c, HasDerivAt (fun s => w s c) (w s c * (-(1 / T))) s := fun s c => by
    have := (((hasDerivAt_id s).div_const T).neg.sub_const (μ * (c - c₀))).exp
    exact this
  have dwc : ∀ s c, HasDerivAt (fun c => w s c) (w s c * (-(μ * 1))) c := fun s c => by
    have := ((((hasDerivAt_id c).sub_const c₀).const_mul μ).const_sub (-(s / T))).exp
    exact this
  have key := outflow (A := fun s c => w s c * ‖u s c‖ ^ 2) (A' := fun s c => w s c * (-(1 / T)) * ‖u s c‖ ^ 2 + w s c * (2 * (⟪u s c, -(V s c (D s c)) - ρ s c⟫_ℂ).re))
    (B := fun s c => w s c * N s c) (B' := fun s c => w s c * (-(μ * 1)) * N s c + w s c * ((⟪D s c, V' s c (D s c)⟫_ℂ).re + 2 * (⟪u s c, V s c (D s c)⟫_ℂ).re))
    (R := fun s c => T * ‖ρ s c‖ ^ 2) T0.le c01 (wc.mul (uc.norm.pow 2))
    (((wc.mul continuous_const).mul (uc.norm.pow 2)).add (wc.mul (continuous_const.mul (Complex.continuous_re.comp (uc.inner (VD.neg.sub ρc))))))
    (wc.mul Nc) (((wc.mul continuous_const).mul Nc).add (wc.mul ((Complex.continuous_re.comp (Dc.inner VD')).add (continuous_const.mul (Complex.continuous_re.comp (uc.inner VD)))))) (continuous_const.mul (ρc.norm.pow 2))
    (fun s hs c hc => (dws s c).mul (slope_square (du s hs c hc)))
    (fun s hs c hc => (dwc s c).mul (slope_energy (dD s hs c hc) (dV s hs c hc) (self s (Ioo_subset_Icc_self hs) c (Ioo_subset_Icc_self hc))))
    (fun s hs c hc => by
      refine absorbs T0 (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ?_) (V s c) (V' s c) (D s c) (u s c) (ρ s c) (grow s (Ioo_subset_Icc_self hs) c (Ioo_subset_Icc_self hc) (D s c))
      have a : 0 ≤ s / T := div_nonneg hs.1.le T0.le
      have b : 0 ≤ μ * (c - c₀) := mul_nonneg μ0 (sub_nonneg.mpr hc.1.le)
      linarith)
  set E := Real.exp (-1 - μ * (c₁ - c₀)) with hE
  have E0 : 0 < E := Real.exp_pos _
  have lowc : ∀ {f : ℝ → ℝ → ℝ}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) → ∀ s, Continuous (f s) := fun hf s => hf.comp (by fun_prop : Continuous fun c : ℝ => (s, c))
  have lows : ∀ {f : ℝ → ℝ → ℝ}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) → ∀ c, Continuous fun s => f s c := fun hf c => hf.comp (by fun_prop : Continuous fun s : ℝ => (s, c))
  have un : Continuous fun p : ℝ × ℝ => ‖u p.1 p.2‖ ^ 2 := uc.norm.pow 2
  have un' : ∀ s, Continuous fun c => ‖u s c‖ ^ 2 := fun s => lowc (f := fun s c => ‖u s c‖ ^ 2) un s
  have wn : ∀ s, Continuous fun c => w s c * ‖u s c‖ ^ 2 := fun s => lowc (f := fun s c => w s c * ‖u s c‖ ^ 2) (wc.mul un) s
  have Nn : ∀ c, Continuous fun s => N s c := fun c => lows (f := N) Nc c
  have wN : ∀ c, Continuous fun s => w s c * N s c := fun c => lows (f := fun s c => w s c * N s c) (wc.mul Nc) c
  have p1 : E * ∫ c in c₀..c₁, ‖u T c‖ ^ 2 ≤ ∫ c in c₀..c₁, (w T c * ‖u T c‖ ^ 2 - w 0 c * ‖u 0 c‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on c01 ((continuous_const.mul (un' T)).intervalIntegrable _ _) (((wn T).sub (wn 0)).intervalIntegrable _ _) fun c hc => ?_
    rw [u0 c hc, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [div_self T0.ne']
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right hc.2 c₀) μ0
    linarith
  have p2 : E * ∫ s in (0 : ℝ)..T, N s c₁ ≤ ∫ s in (0 : ℝ)..T, (w s c₁ * N s c₁ - w s c₀ * N s c₀) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on T0.le ((continuous_const.mul (Nn c₁)).intervalIntegrable _ _) (((wN c₁).sub (wN c₀)).intervalIntegrable _ _) fun s hs => ?_
    have z : N s c₀ = 0 := by
      show (⟪D s c₀, V s c₀ (D s c₀)⟫_ℂ).re = 0
      rw [D0 s hs, inner_zero_left, Complex.zero_re]
    rw [z, mul_zero, sub_zero]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pos s hs c₁ (right_mem_Icc.mpr c01) _)
    have : s / T ≤ 1 := (div_le_one T0).mpr hs.2
    linarith
  have all : E * ((∫ c in c₀..c₁, ‖u T c‖ ^ 2) + ∫ s in (0 : ℝ)..T, N s c₁) ≤ T * ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖ρ s c‖ ^ 2 := by
    rw [mul_add]
    refine (add_le_add p1 p2).trans (key.trans (le_of_eq ?_))
    simp only [intervalIntegral.integral_const_mul]
  have inv : Real.exp (1 + μ * (c₁ - c₀)) * E = 1 := by
    rw [hE, ← Real.exp_add, show 1 + μ * (c₁ - c₀) + (-1 - μ * (c₁ - c₀)) = 0 by ring, Real.exp_zero]
  calc _ = Real.exp (1 + μ * (c₁ - c₀)) * (E * ((∫ c in c₀..c₁, ‖u T c‖ ^ 2) + ∫ s in (0 : ℝ)..T, N s c₁)) := by rw [← mul_assoc, inv, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left all (Real.exp_pos _).le

/-- **A content of the inside.** `h s c` is its energy in the pace in which the sphere shrinks evenly. It may depend on how far the sphere has shrunk, `s`, and on `c = a ^ 2 * b`. `h'` is its slope in `c`. On the rectangle the energy is at most `M`, and it falls with `c` at most at the rate `M'`. -/
structure Content (h h' : ℝ → ℝ → W →L[ℂ] W) (T c₀ c₁ M M' : ℝ) : Prop where
  whole : Continuous fun p : ℝ × ℝ => h p.1 p.2
  whole' : Continuous fun p : ℝ × ℝ => h' p.1 p.2
  slope : ∀ s c, HasDerivAt (h s) (h' s c) c
  self : ∀ s c, adjoint (h s c) = h s c
  below : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ∀ x, (⟪x, h s c x⟫_ℂ).re ≤ M * ‖x‖ ^ 2
  falls : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ∀ x, -(M' * ‖x‖ ^ 2) ≤ (⟪x, h' s c x⟫_ℂ).re
  nonneg : 0 ≤ M'

/-- **The equation without time for the inside of a black hole with any content.** The sphere has the size `b = r - s`. The equation is `∂_s ∂_c Ψ = - κ (κ - h) Ψ`. `G` is the slope of `Ψ` in `c`. -/
structure Timeless (κ : ℝ) (h : ℝ → ℝ → W →L[ℂ] W) (T c₀ c₁ : ℝ) (Ψ G : ℝ → ℝ → W) : Prop where
  whole : Continuous fun p : ℝ × ℝ => Ψ p.1 p.2
  whole' : Continuous fun p : ℝ × ℝ => G p.1 p.2
  along : ∀ s ∈ Icc 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (Ψ s) (G s c) c
  inward : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (fun s => G s c) (-((κ : ℂ) • ((κ : ℂ) • Ψ s c - h s c (Ψ s c)))) s

/-- **What Schrödinger's equation says for the known black holes.** The known inside with the mass `m` has `b = r - s` and `c = 2 m - b = n + s`. Along each of these paths `φ` follows Schrödinger's equation with the energy `h`. So `φ s c` is the state of the content in the black hole that passes through the sizes `s` and `c`. The other three are the slopes of `φ`. -/
structure Story (h : ℝ → ℝ → W →L[ℂ] W) (φ φc φs φcs : ℝ → ℝ → W) : Prop where
  whole : Continuous fun p : ℝ × ℝ => φ p.1 p.2
  wholec : Continuous fun p : ℝ × ℝ => φc p.1 p.2
  wholecs : Continuous fun p : ℝ × ℝ => φcs p.1 p.2
  inc : ∀ s c, HasDerivAt (φ s) (φc s c) c
  ins : ∀ s c, HasDerivAt (fun s => φ s c) (φs s c) s
  incs : ∀ s c, HasDerivAt (fun s => φc s c) (φcs s c) s
  law : ∀ s c, φs s c + φc s c = -(Complex.I • h s c (φ s c))

/-- The quick turning that belongs to the two sizes of space, times the story of the content. -/
noncomputable def wave (κ : ℝ) (φ : ℝ → ℝ → W) (s c : ℝ) : W := turn (κ * (c + s)) • φ s c

/-- The slope of `wave` in `c`. -/
noncomputable def waveSlope (κ : ℝ) (φ φc : ℝ → ℝ → W) (s c : ℝ) : W := turn (κ * (c + s)) • ((Complex.I * κ) • φ s c + φc s c)

theorem turn_shift (κ a x : ℝ) : HasDerivAt (fun x : ℝ => turn (κ * (x + a))) (Complex.I * κ * turn (κ * (x + a))) x := by
  have := HasDerivAt.scomp (g₁ := fun x : ℝ => turn (κ * x)) x (Anyroom.turn_moves κ (x + a)) ((hasDerivAt_id x).add_const a)
  simpa [Function.comp_def] using this

omit [CompleteSpace W] in
theorem wave_slope (κ : ℝ) {h : ℝ → ℝ → W →L[ℂ] W} {φ φc φs φcs : ℝ → ℝ → W} (st : Story h φ φc φs φcs) (s c : ℝ) : HasDerivAt (wave κ φ s) (waveSlope κ φ φc s c) c := by
  refine ((turn_shift κ s c).smul (st.inc s c)).congr_deriv ?_
  unfold waveSlope
  module

omit [CompleteSpace W] in
/-- **The wave solves the equation without time up to one term.** The rest is the mixed slope of the story. It does not grow with `κ`. -/
theorem wave_inward (κ : ℝ) {h : ℝ → ℝ → W →L[ℂ] W} {φ φc φs φcs : ℝ → ℝ → W} (st : Story h φ φc φs φcs) (s c : ℝ) :
    HasDerivAt (fun s => waveSlope κ φ φc s c) (-((κ : ℂ) • ((κ : ℂ) • wave κ φ s c - h s c (wave κ φ s c))) + turn (κ * (c + s)) • φcs s c) s := by
  have t : HasDerivAt (fun s : ℝ => turn (κ * (c + s))) (Complex.I * κ * turn (κ * (c + s))) s := by
    have := turn_shift κ c s
    simpa only [add_comm c] using this
  refine (t.smul (((st.ins s c).const_smul (Complex.I * (κ : ℂ))).add (st.incs s c))).congr_deriv ?_
  have e : φs s c = -(Complex.I • h s c (φ s c)) - φc s c := eq_sub_of_add_eq (st.law s c)
  have i2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  show turn (κ * (c + s)) • ((Complex.I * (κ : ℂ)) • φs s c + φcs s c) + (Complex.I * κ * turn (κ * (c + s))) • ((Complex.I * (κ : ℂ)) • φ s c + φc s c) = _
  rw [e]
  unfold wave
  rw [map_smul]
  have a : (Complex.I * (κ : ℂ)) • -(Complex.I • h s c (φ s c)) = (κ : ℂ) • h s c (φ s c) := by
    rw [smul_neg, smul_smul, mul_right_comm, i2, neg_one_mul, neg_smul, neg_neg]
  have b : (Complex.I * (κ : ℂ) * turn (κ * (c + s))) • (Complex.I * (κ : ℂ)) • φ s c = -((κ : ℂ) * κ * turn (κ * (c + s))) • φ s c := by
    rw [smul_smul]
    congr 1
    linear_combination (κ : ℂ) * κ * turn (κ * (c + s)) * i2
  rw [smul_sub, a, smul_add (Complex.I * (κ : ℂ) * turn (κ * (c + s))), b]
  module

/-- **The size of the error.** It does not grow with `κ`. -/
noncomputable def size (κ T c₀ c₁ M M' : ℝ) (φcs : ℝ → ℝ → W) : ℝ := Real.exp (1 + M' / (κ - M) * (c₁ - c₀)) * (T * ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖φcs s c‖ ^ 2)

/-- **The size of the sphere is a clock for every content, up to a small error.** `Ψ` is any solution of the equation without time that agrees with the wave of the story on the two near edges. Then it stays close to this wave on the far edges. The first term compares the slopes at the last size of the sphere, the second the states themselves at the largest `c`. -/
theorem shows {κ T c₀ c₁ M M' : ℝ} (T0 : 0 < T) (c01 : c₀ ≤ c₁) (κ0 : 0 < κ) (κM : M < κ) {h h' : ℝ → ℝ → W →L[ℂ] W} (ct : Content h h' T c₀ c₁ M M')
    {φ φc φs φcs Ψ G : ℝ → ℝ → W} (st : Story h φ φc φs φcs) (so : Timeless κ h T c₀ c₁ Ψ G)
    (edge : ∀ s ∈ Icc 0 T, Ψ s c₀ = wave κ φ s c₀) (start : ∀ c ∈ Icc c₀ c₁, G 0 c = waveSlope κ φ φc 0 c) :
    (∫ c in c₀..c₁, ‖G T c - waveSlope κ φ φc T c‖ ^ 2) + κ * (κ - M) * ∫ s in (0 : ℝ)..T, ‖Ψ s c₁ - wave κ φ s c₁‖ ^ 2 ≤ size κ T c₀ c₁ M M' φcs := by
  have d0 : 0 < κ - M := sub_pos.mpr κM
  have tc : Continuous fun p : ℝ × ℝ => turn (κ * (p.2 + p.1)) := (Lawstands.turn_cont κ).comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 + p.1)
  have wc : Continuous fun p : ℝ × ℝ => wave κ φ p.1 p.2 := tc.smul st.whole
  have wc' : Continuous fun p : ℝ × ℝ => waveSlope κ φ φc p.1 p.2 := tc.smul ((st.whole.const_smul (Complex.I * (κ : ℂ))).add st.wholec)
  let V : ℝ → ℝ → W →L[ℂ] W := fun s c => (κ : ℂ) • ((κ : ℂ) • 1 - h s c)
  let V' : ℝ → ℝ → W →L[ℂ] W := fun s c => (κ : ℂ) • (-h' s c)
  have Vv : ∀ s c x, V s c x = (κ : ℂ) • ((κ : ℂ) • x - h s c x) := fun s c x => rfl
  have Vr : ∀ s c x, (⟪x, V s c x⟫_ℂ).re = κ * (κ * ‖x‖ ^ 2 - (⟪x, h s c x⟫_ℂ).re) := fun s c x => by
    rw [Vv, inner_smul_right, inner_sub_right, inner_smul_right, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
    norm_cast
  have Vr' : ∀ s c x, (⟪x, V' s c x⟫_ℂ).re = κ * -(⟪x, h' s c x⟫_ℂ).re := fun s c x => by
    show (⟪x, (κ : ℂ) • -(h' s c x)⟫_ℂ).re = _
    rw [inner_smul_right, inner_neg_right, Complex.re_ofReal_mul, Complex.neg_re]
  have low : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ∀ x, κ * (κ - M) * ‖x‖ ^ 2 ≤ (⟪x, V s c x⟫_ℂ).re := fun s hs c hc x => by
    rw [Vr, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ κ0.le
    have := ct.below s hs c hc x
    linarith
  have key := energy (V := V) (V' := V') (D := fun s c => Ψ s c - wave κ φ s c) (u := fun s c => G s c - waveSlope κ φ φc s c) (ρ := fun s c => turn (κ * (c + s)) • φcs s c)
    T0 c01 (div_nonneg ct.nonneg d0.le : 0 ≤ M' / (κ - M)) ((continuous_const.sub ct.whole).const_smul (κ : ℂ)) (ct.whole'.neg.const_smul (κ : ℂ))
    (fun s _ c _ => ((ct.slope s c).const_sub _).const_smul (κ : ℂ))
    (fun s _ c _ => by
      show adjoint ((κ : ℂ) • ((κ : ℂ) • (1 : W →L[ℂ] W) - h s c)) = _
      rw [map_smulₛₗ, map_sub, map_smulₛₗ, ct.self, Complex.conj_ofReal]
      rw [show adjoint (1 : W →L[ℂ] W) = 1 from star_one _])
    (fun s hs c hc x => le_trans (by positivity) (low s hs c hc x))
    (fun s hs c hc x => by
      rw [Vr']
      calc κ * -(⟪x, h' s c x⟫_ℂ).re ≤ κ * (M' * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith [ct.falls s hs c hc x]) κ0.le
        _ = M' / (κ - M) * (κ * (κ - M) * ‖x‖ ^ 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (low s hs c hc x) (div_nonneg ct.nonneg d0.le))
    (so.whole.sub wc) (so.whole'.sub wc') (tc.smul st.wholecs)
    (fun s hs c hc => (so.along s (Ioo_subset_Icc_self hs) c hc).sub (wave_slope κ st s c))
    (fun s hs c hc => ((so.inward s hs c hc).sub (wave_inward κ st s c)).congr_deriv (by
      rw [Vv, map_sub]
      module))
    (fun s hs => sub_eq_zero.mpr (edge s hs)) (fun c hc => sub_eq_zero.mpr (start c hc))
  have n1 : ∀ s c, ‖turn (κ * (c + s)) • φcs s c‖ = ‖φcs s c‖ := fun s c => by rw [norm_smul, turn_norm, one_mul]
  simp only [n1] at key
  refine le_trans (add_le_add_left ?_ _) key
  have dc : Continuous fun s => Ψ s c₁ - wave κ φ s c₁ := (so.whole.sub wc).comp (by fun_prop : Continuous fun s : ℝ => (s, c₁))
  have Vc1 : Continuous fun s => (⟪Ψ s c₁ - wave κ φ s c₁, V s c₁ (Ψ s c₁ - wave κ φ s c₁)⟫_ℂ).re :=
    Complex.continuous_re.comp (dc.inner (((continuous_const.sub (ct.whole.comp (by fun_prop : Continuous fun s : ℝ => (s, c₁)))).const_smul (κ : ℂ)).clm_apply dc))
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on T0.le ((continuous_const.mul (dc.norm.pow 2)).intervalIntegrable _ _) (Vc1.intervalIntegrable _ _) fun s hs => low s hs c₁ (right_mem_Icc.mpr c01) _

omit [CompleteSpace W] in
theorem wave_near (κ : ℝ) (φ : ℝ → ℝ → W) (s c : ℝ) (x : W) : ‖turn (-(κ * (c + s))) • x - φ s c‖ = ‖x - wave κ φ s c‖ := by
  have o : turn (κ * (c + s)) * turn (-(κ * (c + s))) = 1 := by
    rw [← turn_add, neg_add_cancel]
    simp [turn]
  have e : x - wave κ φ s c = turn (κ * (c + s)) • (turn (-(κ * (c + s))) • x - φ s c) := by
    rw [smul_sub, smul_smul, o, one_smul, wave]
  rw [e, norm_smul, turn_norm, one_mul]

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
/-- The error for a part of the rectangle is not larger than for the whole. -/
theorem size_mono {κ T c₀ c c₁ M M' : ℝ} {φcs : ℝ → ℝ → W} (w : Continuous fun p : ℝ × ℝ => φcs p.1 p.2) (T0 : 0 ≤ T) (c0 : c₀ ≤ c) (c1 : c ≤ c₁) (κM : M < κ) (M0 : 0 ≤ M') :
    size κ T c₀ c M M' φcs ≤ size κ T c₀ c₁ M M' φcs := by
  have d0 : 0 < κ - M := sub_pos.mpr κM
  have q : Continuous fun p : ℝ × ℝ => ‖φcs p.1 p.2‖ ^ 2 := w.norm.pow 2
  have ro : ∀ s, Continuous fun c => ‖φcs s c‖ ^ 2 := fun s => q.comp (by fun_prop : Continuous fun c : ℝ => (s, c))
  have inn : ∀ c, Continuous fun s => ∫ c' in c₀..c, ‖φcs s c'‖ ^ 2 := fun c => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s c => ‖φcs s c‖ ^ 2) q _ _
  have pos : 0 ≤ ∫ s in (0 : ℝ)..T, ∫ c' in c₀..c, ‖φcs s c'‖ ^ 2 := intervalIntegral.integral_nonneg T0 fun s _ => intervalIntegral.integral_nonneg c0 fun c _ => by positivity
  unfold size
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (mul_le_mul_of_nonneg_left ?_ T0) (mul_nonneg T0 pos) (Real.exp_pos _).le
  · have := mul_le_mul_of_nonneg_left (sub_le_sub_right c1 c₀) (div_nonneg M0 d0.le)
    linarith
  · refine intervalIntegral.integral_mono_on T0 ((inn c).intervalIntegrable _ _) ((inn c₁).intervalIntegrable _ _) fun s _ => ?_
    exact intervalIntegral.integral_mono_interval le_rfl c0 c1 (Filter.Eventually.of_forall fun c => by positivity) ((ro s).intervalIntegrable _ _)

/-- **The state without time leaves the content in the state that Schrödinger's equation gives.** Ask for the sizes `s` and `c` of space. The answer leaves the content in the state `Ψ s c`, up to a factor. In the mean over all sizes this is the state `φ s c` of the content in the black hole that passes through these sizes, and the mean square of the error is at most a number that does not grow with `κ`, divided by `κ (κ - M)`. -/
theorem in_mean {κ T c₀ c₁ M M' : ℝ} (T0 : 0 < T) (c01 : c₀ ≤ c₁) (κ0 : 0 < κ) (κM : M < κ) {h h' : ℝ → ℝ → W →L[ℂ] W} (ct : Content h h' T c₀ c₁ M M')
    {φ φc φs φcs Ψ G : ℝ → ℝ → W} (st : Story h φ φc φs φcs) (so : Timeless κ h T c₀ c₁ Ψ G)
    (edge : ∀ s ∈ Icc 0 T, Ψ s c₀ = wave κ φ s c₀) (start : ∀ c ∈ Icc c₀ c₁, G 0 c = waveSlope κ φ φc 0 c) :
    ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖turn (-(κ * (c + s))) • Ψ s c - φ s c‖ ^ 2 ≤ (c₁ - c₀) * size κ T c₀ c₁ M M' φcs / (κ * (κ - M)) := by
  have d0 : 0 < κ * (κ - M) := mul_pos κ0 (sub_pos.mpr κM)
  simp only [wave_near]
  have tc : Continuous fun p : ℝ × ℝ => turn (κ * (p.2 + p.1)) := (Lawstands.turn_cont κ).comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 + p.1)
  have q : Continuous fun p : ℝ × ℝ => ‖Ψ p.1 p.2 - wave κ φ p.1 p.2‖ ^ 2 := (so.whole.sub (tc.smul st.whole)).norm.pow 2
  have q' : Continuous fun p : ℝ × ℝ => ‖Ψ p.2 p.1 - wave κ φ p.2 p.1‖ ^ 2 := q.comp continuous_swap
  rw [swap (f := fun s c => ‖Ψ s c - wave κ φ s c‖ ^ 2) q T0.le c01]
  have one : ∀ c ∈ Icc c₀ c₁, ∫ s in (0 : ℝ)..T, ‖Ψ s c - wave κ φ s c‖ ^ 2 ≤ size κ T c₀ c₁ M M' φcs / (κ * (κ - M)) := fun c hc => by
    have sub : Icc c₀ c ⊆ Icc c₀ c₁ := Icc_subset_Icc_right hc.2
    have sub' : Ioo c₀ c ⊆ Ioo c₀ c₁ := Ioo_subset_Ioo_right hc.2
    have k := shows T0 hc.1 κ0 κM (c₁ := c) ⟨ct.whole, ct.whole', ct.slope, ct.self, fun s hs c hc => ct.below s hs c (sub hc), fun s hs c hc => ct.falls s hs c (sub hc), ct.nonneg⟩ st
      ⟨so.whole, so.whole', fun s hs c hc => so.along s hs c (sub' hc), fun s hs c hc => so.inward s hs c (sub' hc)⟩ edge fun c hc => start c (sub hc)
    have n : 0 ≤ ∫ c' in c₀..c, ‖G T c' - waveSlope κ φ φc T c'‖ ^ 2 := intervalIntegral.integral_nonneg hc.1 fun c _ => by positivity
    rw [le_div_iff₀' d0]
    have := size_mono (κ := κ) (M := M) (M' := M') st.wholecs T0.le hc.1 hc.2 κM ct.nonneg
    linarith
  have inn : Continuous fun c => ∫ s in (0 : ℝ)..T, ‖Ψ s c - wave κ φ s c‖ ^ 2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun c s => ‖Ψ s c - wave κ φ s c‖ ^ 2) q' _ _
  refine (intervalIntegral.integral_mono_on c01 (inn.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) one).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc]

/-- **At every single size of the sphere.** Here the state is weighted with the momentum that belongs to `c`, that is, `G` takes the place of `Ψ`. Then the error is small at each size of the sphere, in the mean over `c`. -/
theorem at_each_size {κ T c₀ c₁ M M' : ℝ} (T0 : 0 < T) (c01 : c₀ ≤ c₁) (κ0 : 0 < κ) (κM : M < κ) {h h' : ℝ → ℝ → W →L[ℂ] W} (ct : Content h h' T c₀ c₁ M M')
    {φ φc φs φcs Ψ G : ℝ → ℝ → W} (st : Story h φ φc φs φcs) (so : Timeless κ h T c₀ c₁ Ψ G)
    (edge : ∀ s ∈ Icc 0 T, Ψ s c₀ = wave κ φ s c₀) (start : ∀ c ∈ Icc c₀ c₁, G 0 c = waveSlope κ φ φc 0 c) :
    ∫ c in c₀..c₁, ‖turn (-(κ * (c + T))) • ((Complex.I * κ)⁻¹ • G T c) - φ T c‖ ^ 2 ≤ 2 * (size κ T c₀ c₁ M M' φcs + ∫ c in c₀..c₁, ‖φc T c‖ ^ 2) / κ ^ 2 := by
  have d0 : 0 < κ - M := sub_pos.mpr κM
  have i0 : Complex.I * (κ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast κ0.ne')
  have k := shows T0 c01 κ0 κM ct st so edge start
  have n : 0 ≤ κ * (κ - M) * ∫ s in (0 : ℝ)..T, ‖Ψ s c₁ - wave κ φ s c₁‖ ^ 2 := mul_nonneg (mul_pos κ0 d0).le (intervalIntegral.integral_nonneg T0.le fun c _ => by positivity)
  have tc : Continuous fun c : ℝ => turn (κ * (c + T)) := (Lawstands.turn_cont κ).comp (by fun_prop : Continuous fun c : ℝ => c + T)
  have ro : ∀ {f : ℝ → ℝ → W}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) → Continuous (f T) := fun hf => hf.comp (by fun_prop : Continuous fun c : ℝ => (T, c))
  have gc : Continuous fun c => G T c - waveSlope κ φ φc T c := (ro so.whole').sub (tc.smul (((ro st.whole).const_smul (Complex.I * (κ : ℂ))).add (ro st.wholec)))
  have wc : Continuous fun c => wave κ φ T c := tc.smul (ro st.whole)
  simp only [wave_near]
  have pt : ∀ c, ‖(Complex.I * (κ : ℂ))⁻¹ • G T c - wave κ φ T c‖ ^ 2 ≤ 2 / κ ^ 2 * (‖G T c - waveSlope κ φ φc T c‖ ^ 2 + ‖φc T c‖ ^ 2) := fun c => by
    have e : (Complex.I * (κ : ℂ))⁻¹ • G T c - wave κ φ T c = (Complex.I * (κ : ℂ))⁻¹ • ((G T c - waveSlope κ φ φc T c) + turn (κ * (c + T)) • φc T c) := by
      have : waveSlope κ φ φc T c = (Complex.I * (κ : ℂ)) • wave κ φ T c + turn (κ * (c + T)) • φc T c := by
        unfold waveSlope wave
        module
      rw [this, show G T c - ((Complex.I * (κ : ℂ)) • wave κ φ T c + turn (κ * (c + T)) • φc T c) + turn (κ * (c + T)) • φc T c = G T c - (Complex.I * (κ : ℂ)) • wave κ φ T c by abel, smul_sub, smul_smul, inv_mul_cancel₀ i0, one_smul]
    have t := norm_add_le (G T c - waveSlope κ φ φc T c) (turn (κ * (c + T)) • φc T c)
    rw [norm_smul (turn _), turn_norm, one_mul] at t
    have m : ‖(Complex.I * (κ : ℂ))⁻¹‖ = κ⁻¹ := by rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg κ0.le]
    rw [e, norm_smul, m, mul_pow, inv_pow, div_eq_mul_inv, mul_comm 2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ (‖G T c - waveSlope κ φ φc T c‖ + ‖φc T c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) t 2
      _ ≤ _ := by nlinarith [sq_nonneg (‖G T c - waveSlope κ φ φc T c‖ - ‖φc T c‖)]
  have c1 := (gc.norm.pow 2)
  have c2 := ((ro st.wholec).norm.pow 2)
  calc _ ≤ ∫ c in c₀..c₁, 2 / κ ^ 2 * (‖G T c - waveSlope κ φ φc T c‖ ^ 2 + ‖φc T c‖ ^ 2) :=
        intervalIntegral.integral_mono_on c01 ((((ro so.whole').const_smul _).sub wc).norm.pow 2 |>.intervalIntegrable _ _) ((continuous_const.mul (c1.add c2)).intervalIntegrable _ _) fun c _ => pt c
    _ = 2 / κ ^ 2 * ((∫ c in c₀..c₁, ‖G T c - waveSlope κ φ φc T c‖ ^ 2) + ∫ c in c₀..c₁, ‖φc T c‖ ^ 2) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    _ ≤ 2 / κ ^ 2 * (size κ T c₀ c₁ M M' φcs + ∫ c in c₀..c₁, ‖φc T c‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

#print axioms swap
#print axioms outflow
#print axioms slope_square
#print axioms slope_energy
#print axioms absorbs
#print axioms energy
#print axioms turn_shift
#print axioms wave_slope
#print axioms wave_inward
#print axioms shows
#print axioms wave_near
#print axioms size_mono
#print axioms in_mean
#print axioms at_each_size
end Anyinside
