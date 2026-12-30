import ModularTime.GowPulse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace ModularTime.Gowdy.Metric
open Real Set Filter Finset
open Complex (I)
open scoped Topology Interval
set_option maxHeartbeats 1200000

/-!
# Exact short-interval correlation sums for polarized Gowdy log-metric increments

Establishes the exact Fourier sums governing two-interval correlations of
short spatial-mean log-metric changes `Δγ̄(I₁)` and `Δγ̄(I₂)`:

1. **Exact real white-noise cancellation (`disjoint_real_sum`):**
   For every real shift `τ` and step `δ` with `|δ| ≤ τ` and `τ + |δ| ≤ π`,
   `∑_{k≥1} sin²(kδ) cos(2kτ) / k² = -δ² / 2` (the `O(|δ|)` cusp cancels
   identically; in particular consecutive/disjoint increments have zero leading
   symmetrized covariance).
2. **Exact adjacent quantum commutator (`adjacent_imag_integral`, `adjacent_imag_bound`):**
   For every `|δ| ≤ π/3`,
   `∑_{k≥1} sin²(kδ) sin(2kδ) / k² = ∫_0^δ log(2 cos u) du`,
   and for `0 < |δ| ≤ π/4`, `|sum / δ - log 2| ≤ δ² / 3`, giving the exact
   universal ratio `± (2 log 2) / π` against the single-step cusp `π|δ|/2`.
3. **Exact non-echo vanishing (`nonecho_imag_bound`):**
   For every shift `τ ∈ (0, π)` and `|δ|` staying strictly inside `(0, π)`,
   `|∑_{k≥1} sin²(kδ) sin(2kτ) / k²| = O(δ²)`, so both real and imaginary
   short-interval cross-correlations vanish at `O(|δ|)` whenever `τ ∉ πℤ`.
4. **Exact topological `π`-echo (`echo_sum`):**
   At every integer half-period `τ = m π`, `e^{2 i k m π} = 1`, restoring the
   full cusp `|δ|(π - |δ|)/2`.
-/

/-- Exact real part of the two-interval sum for any shift `τ` with
`|δ| ≤ τ` and `τ + |δ| ≤ π`: the linear `O(|δ|)` term cancels identically,
leaving `-δ²/2`. -/
theorem disjoint_real_sum {τ δ : ℝ} (h1 : |δ| ≤ τ) (h2 : τ + |δ| ≤ π) :
    HasSum (fun n : ℕ => sin (((n : ℝ) + 1) * δ)^2 * cos (2 * ((n : ℝ) + 1) * τ) / ((n : ℝ) + 1)^2)
      (-(δ^2 / 2)) := by
  have hτ0 : 0 ≤ τ := (abs_nonneg δ).trans h1
  have hτ : |τ| ≤ π := by rw [abs_of_nonneg hτ0]; linarith [abs_nonneg δ]
  have hp : |τ + δ| ≤ π := by
    have : 0 ≤ τ + δ := by linarith [(abs_le.mp h1).1]
    rw [abs_of_nonneg this]; linarith [(abs_le.mp h1).2, le_abs_self δ]
  have hm : |τ - δ| ≤ π := by
    have : 0 ≤ τ - δ := by linarith [(abs_le.mp h1).2]
    rw [abs_of_nonneg this]; linarith [(abs_le.mp h1).1, neg_le_abs δ]
  have hsum := (((folded hp).add (folded hm)).sub ((folded hτ).mul_left 2)).mul_left (1 / 2)
  convert hsum using 1
  · funext n
    set x := ((n : ℝ) + 1) * δ
    set y := ((n : ℝ) + 1) * τ
    have htrig : sin x^2 * cos (2 * y) =
        (1 / 2) * (sin (y + x)^2 + sin (y - x)^2 - 2 * sin y^2) := by
      have hca : cos (2 * (y + x)) = cos (2 * y) * cos (2 * x) - sin (2 * y) * sin (2 * x) := by
        rw [mul_add, Real.cos_add]
      have hcb : cos (2 * (y - x)) = cos (2 * y) * cos (2 * x) + sin (2 * y) * sin (2 * x) := by
        rw [mul_sub, Real.cos_sub]
      rw [sin_sq_eq_half_sub x, sin_sq_eq_half_sub (y + x), sin_sq_eq_half_sub (y - x),
        sin_sq_eq_half_sub y, hca, hcb]; ring
    have hax : ((n : ℝ) + 1) * (τ + δ) = y + x := by dsimp only [x, y]; ring
    have hbx : ((n : ℝ) + 1) * (τ - δ) = y - x := by dsimp only [x, y]; ring
    have h2y : 2 * ((n : ℝ) + 1) * τ = 2 * y := by dsimp only [y]; ring
    rw [hax, hbx, h2y, htrig]; ring
  · have ha1 : |τ + δ| = τ + δ := abs_of_nonneg (by linarith [(abs_le.mp h1).1])
    have ha2 : |τ - δ| = τ - δ := abs_of_nonneg (by linarith [(abs_le.mp h1).2])
    have ha3 : |τ| = τ := abs_of_nonneg hτ0
    rw [ha1, ha2, ha3]; ring

/-- Specialization to integer separation `r ≥ 1` (including adjacent `r = 1`). -/
theorem separated_real_sum {r : ℕ} {δ : ℝ} (hr : 1 ≤ r) (h : ((r : ℝ) + 1) * |δ| ≤ π) :
    HasSum (fun n : ℕ => sin (((n : ℝ) + 1) * δ)^2 *
        cos (2 * ((n : ℝ) + 1) * ((r : ℝ) * δ)) / ((n : ℝ) + 1)^2)
      (-(δ^2 / 2)) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h1 : |δ| ≤ (r : ℝ) * |δ| := le_mul_of_one_le_left (abs_nonneg δ) hr1
  have h2 : (r : ℝ) * |δ| + |δ| ≤ π := by linarith
  have hds := disjoint_real_sum h1 h2
  convert hds using 1
  funext n
  rcases le_total 0 δ with hδ | hδ
  · rw [abs_of_nonneg hδ]
  · rw [abs_of_nonpos hδ]
    have : 2 * ((n : ℝ) + 1) * ((r : ℝ) * -δ) = -(2 * ((n : ℝ) + 1) * ((r : ℝ) * δ)) := by ring
    rw [this, Real.cos_neg]

/-- Topological `π`-echo: at any integer multiple `m * π`, the phase factor
`exp(2 i k m π)` equals `1` identically. -/
theorem echo_phase (m : ℤ) (n : ℕ) :
    Complex.exp (((2 * ((n : ℝ) + 1) * ((m : ℝ) * π) : ℝ) : ℂ) * I) = 1 := by
  have h : (((2 * ((n : ℝ) + 1) * ((m : ℝ) * π) : ℝ) : ℂ) * I) =
      (((n + 1 : ℤ) * m : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-- Summability of any bounded numerator divided by `(n+1)^2`. -/
theorem summable_div_sq {f : ℕ → ℝ} {C : ℝ} (h : ∀ n, |f n| ≤ C) :
    Summable (fun n : ℕ => f n / ((n : ℝ) + 1)^2) := by
  apply Summable.of_norm_bounded (inverse_power.summable.mul_left C)
  intro n
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)^2)]
  calc |f n| / ((n : ℝ) + 1)^2
      ≤ C / ((n : ℝ) + 1)^2 := div_le_div_of_nonneg_right (h n) (by positivity)
    _ = C * (1 / ((n : ℝ) + 1)^2) := by ring

/-- Exact alternating-series identity for the adjacent imaginary sum:
`∑_{k≥1} sin²(kδ) sin(2kδ) / k² = ∑_{k≥1} (-1)^{k-1} sin(2kδ) / (2 k²)`. -/
theorem adjacent_imag_eq_alt (δ : ℝ) :
    HasSum (fun n : ℕ => sin (((n : ℝ) + 1) * δ)^2 * sin (2 * ((n : ℝ) + 1) * δ) / ((n : ℝ) + 1)^2)
      (∑' n : ℕ, (-1 : ℝ)^n * sin (2 * ((n : ℝ) + 1) * δ) / (2 * ((n : ℝ) + 1)^2)) := by
  set f : ℕ → ℝ := fun n => sin (2 * ((n : ℝ) + 1) * δ) / ((n : ℝ) + 1)^2
  set g : ℕ → ℝ := fun n => (-1 : ℝ)^n * f n / 2
  have hge : (fun n : ℕ => (-1 : ℝ)^n * sin (2 * ((n : ℝ) + 1) * δ) / (2 * ((n : ℝ) + 1)^2)) = g := by
    funext n; dsimp only [f, g]; field_simp
  rw [hge]
  have hs1 : Summable f := summable_div_sq (C := 1) (fun _ => abs_sin_le_one _)
  have hs2 : Summable (fun n : ℕ => sin (4 * ((n : ℝ) + 1) * δ) / ((n : ℝ) + 1)^2) :=
    summable_div_sq (C := 1) (fun _ => abs_sin_le_one _)
  have halt : Summable g := by
    apply Summable.of_norm_bounded (hs1.abs.mul_left (1 / 2))
    intro n
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf; exact le_rfl
  have heven_f : Summable (fun m : ℕ => f (2 * m)) := hs1.comp_injective (fun _ _ h => by omega)
  have hodd_f : Summable (fun m : ℕ => f (2 * m + 1)) := hs1.comp_injective (fun _ _ h => by omega)
  have heven_g : Summable (fun m : ℕ => g (2 * m)) := halt.comp_injective (fun _ _ h => by omega)
  have hodd_g : Summable (fun m : ℕ => g (2 * m + 1)) := halt.comp_injective (fun _ _ h => by omega)
  have hsplit_f : (∑' n, f n) = (∑' m, f (2 * m)) + (∑' m, f (2 * m + 1)) :=
    (tsum_even_add_odd heven_f hodd_f).symm
  have hsplit_g : (∑' n, g n) = (∑' m, g (2 * m)) + (∑' m, g (2 * m + 1)) :=
    (tsum_even_add_odd heven_g hodd_g).symm
  have hodd_eq : (∑' m, f (2 * m + 1)) =
      (1 / 4) * (∑' m : ℕ, sin (4 * ((m : ℝ) + 1) * δ) / ((m : ℝ) + 1)^2) := by
    rw [← tsum_mul_left]
    congr 1; funext m
    dsimp only [f]
    push_cast
    have h1 : 2 * (2 * (m : ℝ) + 1 + 1) * δ = 4 * ((m : ℝ) + 1) * δ := by ring
    have h2 : (2 * (m : ℝ) + 1 + 1)^2 = 4 * ((m : ℝ) + 1)^2 := by ring
    rw [h1, h2]; field_simp
  have hev : (∑' m, g (2 * m)) = (1 / 2) * (∑' m, f (2 * m)) := by
    rw [← tsum_mul_left]; congr 1; funext m
    dsimp only [g]; rw [pow_mul, neg_one_sq, one_pow, one_mul]; ring
  have hod : (∑' m, g (2 * m + 1)) = -(1 / 2) * (∑' m, f (2 * m + 1)) := by
    rw [← tsum_mul_left]; congr 1; funext m
    dsimp only [g]; rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]; ring
  have hcomb := (hs1.hasSum.mul_left (1 / 2)).sub (hs2.hasSum.mul_left (1 / 4))
  convert hcomb using 1
  · funext n
    dsimp only [f]
    have htrig : sin (((n : ℝ) + 1) * δ)^2 * sin (2 * ((n : ℝ) + 1) * δ) =
        (1 / 2) * sin (2 * ((n : ℝ) + 1) * δ) - (1 / 4) * sin (4 * ((n : ℝ) + 1) * δ) := by
      set x := ((n : ℝ) + 1) * δ
      have h2 : sin (4 * x) = 2 * sin (2 * x) * cos (2 * x) := by
        rw [show 4 * x = 2 * (2 * x) by ring, Real.sin_two_mul]
      rw [show 2 * ((n : ℝ) + 1) * δ = 2 * x by dsimp only [x]; ring,
        show 4 * ((n : ℝ) + 1) * δ = 4 * x by dsimp only [x]; ring,
        sin_sq_eq_half_sub x, h2]
      ring
    rw [htrig]; ring
  · rw [hsplit_g, hev, hod, hsplit_f, hodd_eq]; ring

/-- Damped partial sum `S_N(r, u) = ∑_{n < N} (-1)^n r^{n+1} cos(2(n+1)u) / (n+1)`. -/
def dampedCos (N : ℕ) (r u : ℝ) : ℝ :=
  ∑ n ∈ range N, (-1 : ℝ)^n * r^(n + 1) * cos (2 * ((n : ℝ) + 1) * u) / ((n : ℝ) + 1)

/-- Uniform error bound `|S_N(r, u) - ½ log(1 + 2 r cos(2u) + r²)| ≤ r^{N+1} / (1 - r)`
for `0 ≤ r < 1`, proved via elementary finite geometric sum + MVT in `r`. -/
theorem dampedCos_approx (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : ℝ) :
    |dampedCos N r u - (1 / 2) * Real.log (1 + 2 * r * cos (2 * u) + r^2)| ≤
      r^(N + 1) / (1 - r) := by
  have hdiff : ∀ s ∈ Icc (0 : ℝ) r,
      HasDerivAt (fun w => dampedCos N w u - (1 / 2) * Real.log (1 + 2 * w * cos (2 * u) + w^2))
        ((∑ n ∈ range N, (-1 : ℝ)^n * s^n * cos (2 * ((n : ℝ) + 1) * u)) -
          (cos (2 * u) + s) / (1 + 2 * s * cos (2 * u) + s^2)) s := by
    intro s hs
    have hs1 : s < 1 := hs.2.trans_lt hr1
    have hpos : 0 < 1 + 2 * s * cos (2 * u) + s^2 := by
      have hc : -1 ≤ cos (2 * u) := neg_one_le_cos _
      nlinarith [sq_nonneg (1 - s), hs.1]
    have hd1 : HasDerivAt (fun w => dampedCos N w u)
        (∑ n ∈ range N, (-1 : ℝ)^n * s^n * cos (2 * ((n : ℝ) + 1) * u)) s := by
      unfold dampedCos
      refine HasDerivAt.fun_sum fun n _ => ?_
      have hp := ((hasDerivAt_id' s).pow (n + 1)).const_mul ((-1 : ℝ)^n)
      convert (hp.mul_const (cos (2 * ((n : ℝ) + 1) * u))).div_const ((n : ℝ) + 1) using 1
      push_cast; field_simp
    have hd2 : HasDerivAt (fun w => (1 / 2) * Real.log (1 + 2 * w * cos (2 * u) + w^2))
        ((cos (2 * u) + s) / (1 + 2 * s * cos (2 * u) + s^2)) s := by
      have harg : HasDerivAt (fun w => 1 + 2 * w * cos (2 * u) + w^2) (2 * cos (2 * u) + 2 * s) s := by
        have h1 : HasDerivAt (fun w => 2 * w * cos (2 * u)) (2 * cos (2 * u)) s := by
          convert ((hasDerivAt_id' s).const_mul 2).mul_const (cos (2 * u)) using 1; ring
        have h2 : HasDerivAt (fun w => w^2) (2 * s) s := by
          convert (hasDerivAt_id' s).pow 2 using 1; ring
        convert ((hasDerivAt_const s (1 : ℝ)).add h1).add h2 using 1; ring
      convert (harg.log hpos.ne').const_mul (1 / 2) using 1
      field_simp
    exact hd1.sub hd2
  have hbound : ∀ s ∈ Icc (0 : ℝ) r,
      ‖(∑ n ∈ range N, (-1 : ℝ)^n * s^n * cos (2 * ((n : ℝ) + 1) * u)) -
        (cos (2 * u) + s) / (1 + 2 * s * cos (2 * u) + s^2)‖ ≤ r^N / (1 - r) := by
    intro s hs
    have hs1 : s < 1 := hs.2.trans_lt hr1
    set z : ℂ := -((s : ℂ) * Complex.exp (((2 * u : ℝ) : ℂ) * I))
    have hz_norm : ‖z‖ = s := by
      dsimp only [z]
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1mz_ne : 1 - z ≠ 0 := by
      intro h
      have : 1 ≤ ‖z‖ := by
        have := congrArg norm h
        rw [norm_zero] at this
        have htri := norm_sub_norm_le (1 : ℂ) z
        rw [norm_one, h, norm_zero] at htri
        linarith
      rw [hz_norm] at this; linarith
    have hgeom : (∑ n ∈ range N, z^n) * (1 - z) = 1 - z^N := geom_sum_mul_neg z N
    have hsum_c : (∑ n ∈ range N, z^n) = (1 - z^N) / (1 - z) :=
      eq_div_of_mul_eq h1mz_ne hgeom
    have he2 : Complex.exp (((2 * u : ℝ) : ℂ) * I) * (∑ n ∈ range N, z^n) =
        Complex.exp (((2 * u : ℝ) : ℂ) * I) / (1 - z) -
        Complex.exp (((2 * u : ℝ) : ℂ) * I) * z^N / (1 - z) := by
      rw [hsum_c]; ring
    have hlhs_re : (Complex.exp (((2 * u : ℝ) : ℂ) * I) * (∑ n ∈ range N, z^n)).re =
        ∑ n ∈ range N, (-1 : ℝ)^n * s^n * cos (2 * ((n : ℝ) + 1) * u) := by
      rw [Finset.mul_sum, Complex.re_sum]
      apply Finset.sum_congr rfl; intro n _
      dsimp only [z]
      rw [neg_pow, mul_pow, ← Complex.exp_nat_mul]
      have h1 : Complex.exp (((2 * u : ℝ) : ℂ) * I) *
          Complex.exp ((n : ℂ) * (((2 * u : ℝ) : ℂ) * I)) =
          Complex.exp (((2 * ((n : ℝ) + 1) * u : ℝ) : ℂ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (Complex.exp (((2 * u : ℝ) : ℂ) * I) * ((-1 : ℂ)^n * ((s : ℂ)^n *
              Complex.exp ((n : ℂ) * (((2 * u : ℝ) : ℂ) * I))))).re
          = ((((-1 : ℝ)^n * s^n : ℝ) : ℂ) * Complex.exp (((2 * ((n : ℝ) + 1) * u : ℝ) : ℂ) * I)).re := by
            congr 1
            calc Complex.exp (((2 * u : ℝ) : ℂ) * I) * ((-1 : ℂ)^n * ((s : ℂ)^n *
                    Complex.exp ((n : ℂ) * (((2 * u : ℝ) : ℂ) * I))))
                = (-1 : ℂ)^n * (s : ℂ)^n * (Complex.exp (((2 * u : ℝ) : ℂ) * I) *
                    Complex.exp ((n : ℂ) * (((2 * u : ℝ) : ℂ) * I))) := by ring
              _ = (-1 : ℂ)^n * (s : ℂ)^n * Complex.exp (((2 * ((n : ℝ) + 1) * u : ℝ) : ℂ) * I) := by
                    rw [h1]
              _ = ((((-1 : ℝ)^n * s^n : ℝ) : ℂ) * Complex.exp (((2 * ((n : ℝ) + 1) * u : ℝ) : ℂ) * I)) := by
                    push_cast; ring
        _ = (-1 : ℝ)^n * s^n * cos (2 * ((n : ℝ) + 1) * u) := by
            rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hmain_re : (Complex.exp (((2 * u : ℝ) : ℂ) * I) / (1 - z)).re =
        (cos (2 * u) + s) / (1 + 2 * s * cos (2 * u) + s^2) := by
      have hden : 1 - z = 1 + (s : ℂ) * Complex.exp (((2 * u : ℝ) : ℂ) * I) := by
        dsimp only [z]; ring
      rw [hden, Complex.div_re, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      have hcs : cos (2 * u)^2 + sin (2 * u)^2 = 1 := cos_sq_add_sin_sq (2 * u)
      have hnsq : (1 + s * cos (2 * u)) * (1 + s * cos (2 * u)) +
          (0 + s * sin (2 * u)) * (0 + s * sin (2 * u)) = 1 + 2 * s * cos (2 * u) + s^2 := by
        linear_combination s^2 * hcs
      have hnum : cos (2 * u) * (1 + s * cos (2 * u)) + sin (2 * u) * (0 + s * sin (2 * u)) =
          cos (2 * u) + s := by linear_combination s * hcs
      rw [hnsq, ← add_div, hnum]
    have hdiff_re : (∑ n ∈ range N, (-1 : ℝ)^n * s^n * cos (2 * ((n : ℝ) + 1) * u)) -
        (cos (2 * u) + s) / (1 + 2 * s * cos (2 * u) + s^2) =
        -(Complex.exp (((2 * u : ℝ) : ℂ) * I) * z^N / (1 - z)).re := by
      have := congrArg Complex.re he2
      rw [hlhs_re, Complex.sub_re, hmain_re] at this
      linarith
    rw [Real.norm_eq_abs, hdiff_re, abs_neg]
    have hre_le := Complex.abs_re_le_norm (Complex.exp (((2 * u : ℝ) : ℂ) * I) * z^N / (1 - z))
    rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow, hz_norm] at hre_le
    have hden_ge : 1 - r ≤ ‖1 - z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one, hz_norm] at this
      linarith [hs.2]
    calc _ ≤ s^N / ‖1 - z‖ := hre_le
      _ ≤ r^N / (1 - r) :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ hs.1 hs.2 N) (by linarith) hden_ge
  have hmvt := (convex_Icc (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hdiff s hs).hasDerivWithinAt) hbound
    ⟨le_rfl, hr0⟩ ⟨hr0, le_rfl⟩
  simp only [dampedCos, pow_succ, mul_zero, zero_mul, zero_div, Finset.sum_const_zero,
    add_zero, Real.log_one, sub_zero, Real.norm_eq_abs, abs_of_nonneg hr0] at hmvt
  calc _ ≤ r^N / (1 - r) * r := hmvt
    _ = r^(N + 1) / (1 - r) := by rw [pow_succ]; ring

/-- Damped sine sum equals the integral of `½ log(1 + 2 r cos(2u) + r²)`. -/
theorem dampedSin_hasSum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (δ : ℝ) :
    HasSum (fun n : ℕ => (-1 : ℝ)^n * r^(n + 1) * sin (2 * ((n : ℝ) + 1) * δ) / (2 * ((n : ℝ) + 1)^2))
      (∫ u in (0 : ℝ)..δ, (1 / 2) * Real.log (1 + 2 * r * cos (2 * u) + r^2)) := by
  have hcont : Continuous (fun u : ℝ => (1 / 2) * Real.log (1 + 2 * r * cos (2 * u) + r^2)) := by
    refine continuous_const.mul (Continuous.log ?_ ?_)
    · fun_prop
    · intro u
      have hc : -1 ≤ cos (2 * u) := neg_one_le_cos _
      have : 0 < 1 + 2 * r * cos (2 * u) + r^2 := by nlinarith [sq_nonneg (1 - r)]
      exact this.ne'
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun N : ℕ => r^(N + 1) / (1 - r) * |δ|) atTop (𝓝 0) := by
      have hrp : Tendsto (fun N : ℕ => r^(N + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)
      simpa using (hrp.div_const (1 - r)).mul_const |δ|
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    refine ⟨N0, fun N hN => ?_⟩
    set T := fun x => (∑ n ∈ range N, (-1 : ℝ)^n * r^(n + 1) *
        sin (2 * ((n : ℝ) + 1) * x) / (2 * ((n : ℝ) + 1)^2)) -
      ∫ u in (0 : ℝ)..x, (1 / 2) * Real.log (1 + 2 * r * cos (2 * u) + r^2)
    have hTd : ∀ x : ℝ, HasDerivAt T
        (dampedCos N r x - (1 / 2) * Real.log (1 + 2 * r * cos (2 * x) + r^2)) x := by
      intro x
      have h1 : HasDerivAt (fun w => ∑ n ∈ range N, (-1 : ℝ)^n * r^(n + 1) *
          sin (2 * ((n : ℝ) + 1) * w) / (2 * ((n : ℝ) + 1)^2)) (dampedCos N r x) x := by
        unfold dampedCos
        refine HasDerivAt.fun_sum fun n _ => ?_
        have hs : HasDerivAt (fun w => sin (2 * ((n : ℝ) + 1) * w))
            (cos (2 * ((n : ℝ) + 1) * x) * (2 * ((n : ℝ) + 1))) x := by
          have := ((hasDerivAt_id' x).const_mul (2 * ((n : ℝ) + 1))).sin
          simpa [mul_comm] using this
        convert (hs.const_mul ((-1 : ℝ)^n * r^(n + 1))).div_const (2 * ((n : ℝ) + 1)^2) using 1
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        field_simp
      have h2 := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
      exact h1.sub h2
    have hmvt := (convex_Icc (min 0 δ) (max 0 δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hTd x).hasDerivWithinAt)
      (fun x _ => by rw [Real.norm_eq_abs]; exact dampedCos_approx N hr0 hr1 x)
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    have hT0 : T 0 = 0 := by simp [T]
    rw [hT0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
    rw [Real.dist_eq]
    have hlt := hN0 N hN
    have hpos_r : 0 < 1 - r := by linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hmvt.trans_lt hlt
  · apply Summable.of_norm_bounded (inverse_power.summable.mul_left (1 / 2))
    intro n
    rw [norm_norm, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg hr0 _), abs_of_pos (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1)^2)]
    have hrpow : r^(n + 1) ≤ 1 := pow_le_one₀ hr0 hr1.le
    calc r^(n + 1) * |sin (2 * ((n : ℝ) + 1) * δ)| / (2 * ((n : ℝ) + 1)^2)
        ≤ 1 * 1 / (2 * ((n : ℝ) + 1)^2) := by gcongr; exact abs_sin_le_one _
      _ = 1 / 2 * (1 / ((n : ℝ) + 1)^2) := by field_simp

/-- Elementary dominated convergence for `tsum` along a filter on `ℝ`. -/
private theorem tendsto_tsum_of_bound {α : Type*} {l : Filter α} [l.NeBot]
    {F : α → ℕ → ℝ} {g M : ℕ → ℝ} (hM : Summable M)
    (hlim : ∀ n, Tendsto (fun a => F a n) l (𝓝 (g n)))
    (hbd : ∀ᶠ a in l, ∀ n, |F a n| ≤ M n) :
    Tendsto (fun a => ∑' n, F a n) l (𝓝 (∑' n, g n)) := by
  have hg_bd : ∀ n, |g n| ≤ M n := fun n =>
    le_of_tendsto (hlim n).abs (hbd.mono fun a ha => ha n)
  have hg_sum : Summable g := Summable.of_norm_bounded hM (fun n => by rw [Real.norm_eq_abs]; exact hg_bd n)
  have hM_nn : ∀ n, 0 ≤ M n := fun n => (abs_nonneg (g n)).trans (hg_bd n)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hM.hasSum.tendsto_sum_nat) (ε / 4) (by linarith)
  have htail_M : (∑' n, M n) - (∑ n ∈ range N, M n) < ε / 4 := by
    have hlt := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      ((hM.sum_le_tsum (range N) (fun n _ => hM_nn n))))] at hlt
    exact hlt
  have hfin : Tendsto (fun a => ∑ n ∈ range N, F a n) l (𝓝 (∑ n ∈ range N, g n)) :=
    tendsto_finset_sum _ (fun n _ => hlim n)
  filter_upwards [hbd, Metric.tendsto_nhds.mp hfin (ε / 2) (by linarith)] with a ha hfa
  have hFa_sum : Summable (F a) := Summable.of_norm_bounded hM (fun n => by rw [Real.norm_eq_abs]; exact ha n)
  have hsub_sum : Summable (fun n => F a n - g n) := hFa_sum.sub hg_sum
  have hsplit : (∑' n, F a n) - (∑' n, g n) =
      (∑ n ∈ range N, (F a n - g n)) + (∑' k : ℕ, (F a (k + N) - g (k + N))) := by
    rw [← hFa_sum.tsum_sub hg_sum, ← hsub_sum.sum_add_tsum_nat_add N]
  have htail_abs : |∑' k : ℕ, (F a (k + N) - g (k + N))| ≤
      2 * ((∑' n, M n) - (∑ n ∈ range N, M n)) := by
    have hM_shift : Summable (fun k : ℕ => M (k + N)) := hM.comp_injective (add_left_injective N)
    have hsub_shift : Summable (fun k : ℕ => F a (k + N) - g (k + N)) :=
      hsub_sum.comp_injective (add_left_injective N)
    have h2M : Summable (fun k : ℕ => 2 * M (k + N)) := hM_shift.mul_left 2
    have hpt : ∀ k, |F a (k + N) - g (k + N)| ≤ 2 * M (k + N) := fun k => by
      calc |F a (k + N) - g (k + N)| ≤ |F a (k + N)| + |g (k + N)| := abs_sub _ _
        _ ≤ M (k + N) + M (k + N) := add_le_add (ha _) (hg_bd _)
        _ = 2 * M (k + N) := by ring
    have h1 : |∑' k : ℕ, (F a (k + N) - g (k + N))| ≤ ∑' k : ℕ, |F a (k + N) - g (k + N)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsub_shift.norm
    have h2 : (∑' k : ℕ, |F a (k + N) - g (k + N)|) ≤ ∑' k : ℕ, (2 * M (k + N)) :=
      Summable.tsum_le_tsum hpt hsub_shift.abs h2M
    have h3 : (∑' k : ℕ, (2 * M (k + N))) = 2 * ((∑' n, M n) - (∑ n ∈ range N, M n)) := by
      rw [tsum_mul_left]
      have := hM.sum_add_tsum_nat_add N
      linarith
    linarith
  rw [Real.dist_eq, hsplit, Finset.sum_sub_distrib]
  rw [Real.dist_eq] at hfa
  calc |(∑ n ∈ range N, F a n) - (∑ n ∈ range N, g n) + ∑' k, (F a (k + N) - g (k + N))|
      ≤ |(∑ n ∈ range N, F a n) - (∑ n ∈ range N, g n)| + |∑' k, (F a (k + N) - g (k + N))| :=
        abs_add_le _ _
    _ < ε / 2 + 2 * (ε / 4) := by linarith
    _ = ε := by ring

/-- **Exact adjacent quantum-commutator identity:**
`∑_{k≥1} sin²(kδ) sin(2kδ) / k² = ∫_0^δ log(2 cos u) du` for all `|δ| ≤ π/3`. -/
theorem adjacent_imag_integral {δ : ℝ} (hδ : |δ| ≤ π / 3) :
    HasSum (fun n : ℕ => sin (((n : ℝ) + 1) * δ)^2 * sin (2 * ((n : ℝ) + 1) * δ) / ((n : ℝ) + 1)^2)
      (∫ u in (0 : ℝ)..δ, Real.log (2 * cos u)) := by
  rw [show (∫ u in (0 : ℝ)..δ, Real.log (2 * cos u)) =
      (∑' n : ℕ, (-1 : ℝ)^n * sin (2 * ((n : ℝ) + 1) * δ) / (2 * ((n : ℝ) + 1)^2)) from ?_]
  · exact adjacent_imag_eq_alt δ
  -- Show both the damped sum and the damped integral converge to the two sides as `r ↑ 1`.
  have h1 : Tendsto (fun r : ℝ =>
      ∑' n : ℕ, (-1 : ℝ)^n * r^(n + 1) * sin (2 * ((n : ℝ) + 1) * δ) / (2 * ((n : ℝ) + 1)^2))
      (𝓝[<] 1)
      (𝓝 (∑' n : ℕ, (-1 : ℝ)^n * sin (2 * ((n : ℝ) + 1) * δ) / (2 * ((n : ℝ) + 1)^2))) := by
    have hbound : Summable (fun n : ℕ => (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)^2)) :=
      inverse_power.summable.mul_left (1 / 2)
    refine tendsto_tsum_of_bound hbound (fun n => ?_) ?_
    · have hc : Continuous (fun r : ℝ => (-1 : ℝ)^n * r^(n + 1) *
          sin (2 * ((n : ℝ) + 1) * δ) / (2 * ((n : ℝ) + 1)^2)) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr n
      rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (pow_nonneg hr.1.le _),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1)^2)]
      have hrp : r^(n + 1) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
      calc r^(n + 1) * |sin (2 * ((n : ℝ) + 1) * δ)| / (2 * ((n : ℝ) + 1)^2)
          ≤ 1 * 1 / (2 * ((n : ℝ) + 1)^2) := by gcongr; exact abs_sin_le_one _
        _ = 1 / 2 * (1 / ((n : ℝ) + 1)^2) := by field_simp
  have h2 : Tendsto (fun r : ℝ =>
      ∫ u in (0 : ℝ)..δ, (1 / 2) * Real.log (1 + 2 * r * cos (2 * u) + r^2))
      (𝓝[<] 1)
      (𝓝 (∫ u in (0 : ℝ)..δ, Real.log (2 * cos u))) := by
    -- Elementary uniform bound on `|½ log(1 + 2 r cos(2u) + r²) - log(2 cos u)| ≤ (8/3)(1 - r)`.
    have hcos_ge : ∀ u ∈ uIcc (0 : ℝ) δ, (1 / 2 : ℝ) ≤ cos u := by
      intro u hu
      have hu_abs : |u| ≤ π / 3 := by
        rcases le_total 0 δ with h | h
        · rw [uIcc_of_le h] at hu
          rw [abs_of_nonneg hu.1]
          have hδ' : δ ≤ π / 3 := by rwa [abs_of_nonneg h] at hδ
          linarith [hu.2]
        · rw [uIcc_of_ge h] at hu
          rw [abs_of_nonpos hu.2]
          have hδ' : -δ ≤ π / 3 := by rwa [abs_of_nonpos h] at hδ
          linarith [hu.1]
      rw [← Real.cos_abs]
      have hmono := Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg u, hu_abs.trans (by linarith [pi_pos])⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hu_abs
      simpa [Real.cos_pi_div_three] using hmono
    have hcont1 : ContinuousOn (fun u : ℝ => Real.log (2 * cos u)) (uIcc 0 δ) := by
      refine ContinuousOn.log (continuousOn_const.mul Real.continuous_cos.continuousOn) ?_
      intro u hu; linarith [hcos_ge u hu]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1),
      Ioo_mem_nhdsLT (show 1 - ε / (4 * (|δ| + 1)) < 1 by
        have : 0 < ε / (4 * (|δ| + 1)) := by positivity
        linarith)] with r hr hr2
    have hcont_r : ContinuousOn (fun u : ℝ => (1 / 2) * Real.log (1 + 2 * r * cos (2 * u) + r^2)) (uIcc 0 δ) := by
      refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) ?_)
      intro u _
      have hc : -1 ≤ cos (2 * u) := neg_one_le_cos _
      have hsq : 0 < (1 - r)^2 := sq_pos_of_pos (sub_pos.mpr hr.2)
      have : 0 < 1 + 2 * r * cos (2 * u) + r^2 := by nlinarith [hsq, hr.1, hc]
      exact this.ne'
    rw [Real.dist_eq, ← intervalIntegral.integral_sub (hcont_r.intervalIntegrable) (hcont1.intervalIntegrable)]
    have hpt : ∀ u ∈ uIcc (0 : ℝ) δ,
        ‖(1 / 2) * Real.log (1 + 2 * r * cos (2 * u) + r^2) - Real.log (2 * cos u)‖ ≤
          (8 / 3) * (1 - r) := by
      intro u hu
      have hcu : (1 / 2 : ℝ) ≤ cos u := hcos_ge u hu
      have hc2u : -(1 / 2 : ℝ) ≤ cos (2 * u) := by
        rw [Real.cos_two_mul]; nlinarith
      have hA : (3 / 4 : ℝ) ≤ 1 + 2 * r * cos (2 * u) + r^2 := by
        nlinarith [sq_nonneg (r - 1 / 2), hr.1]
      have hB_eq : 1 + 2 * 1 * cos (2 * u) + 1^2 = (2 * cos u)^2 := by
        rw [Real.cos_two_mul]; ring
      have hB : (1 : ℝ) ≤ (2 * cos u)^2 := by nlinarith
      have hlogB : Real.log (2 * cos u) = (1 / 2) * Real.log ((2 * cos u)^2) := by
        rw [Real.log_pow]; push_cast; ring
      rw [Real.norm_eq_abs, hlogB, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      set A := 1 + 2 * r * cos (2 * u) + r^2
      set B := (2 * cos u)^2
      have hAB : |A - B| ≤ 4 * (1 - r) := by
        have hdiff_AB : A - B = -(1 - r) * (1 + r + 2 * cos (2 * u)) := by
          dsimp only [A]; rw [← hB_eq]; ring
        rw [hdiff_AB, abs_mul, abs_neg, abs_of_pos (by linarith [hr.2])]
        have hc_le : cos (2 * u) ≤ 1 := cos_le_one _
        have hpos_f : 0 ≤ 1 + r + 2 * cos (2 * u) := by linarith [hr.1]
        rw [abs_of_nonneg hpos_f]
        nlinarith [hr.2]
      have hlog_lip : |Real.log A - Real.log B| ≤ (4 / 3) * |A - B| := by
        have hmvt := (convex_Icc (min A B) (max A B)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := Real.log) (f' := fun w => w⁻¹) (C := 4 / 3)
          (fun w hw => (Real.hasDerivAt_log (by
            have : (3 / 4 : ℝ) ≤ min A B := le_min hA (by linarith)
            linarith [hw.1])).hasDerivWithinAt)
          (fun w hw => by
            have hwge : (3 / 4 : ℝ) ≤ w := (le_min hA (by linarith)).trans hw.1
            rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
            exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith))
          ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
        simpa [Real.norm_eq_abs] using hmvt
      linarith
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := (8 / 3) * (1 - r))
      (fun u hu => hpt u (Set.uIoc_subset_uIcc hu))
    rw [Real.norm_eq_abs] at hint
    have hlt : (8 / 3) * (1 - r) * |δ - 0| < ε := by
      rw [sub_zero]
      have h1r : 1 - r < ε / (4 * (|δ| + 1)) := by linarith [hr2.1]
      have hmul : (8 / 3) * (1 - r) * |δ| < (8 / 3) * (ε / (4 * (|δ| + 1))) * (|δ| + 1) := by
        have h1' : (8 / 3) * (1 - r) * |δ| ≤ (8 / 3) * (1 - r) * (|δ| + 1) := by
          nlinarith [hr.2]
        have h2' : (8 / 3) * (1 - r) * (|δ| + 1) < (8 / 3) * (ε / (4 * (|δ| + 1))) * (|δ| + 1) := by
          have : 0 < |δ| + 1 := by positivity
          gcongr
        linarith
      have hsimp : (8 / 3) * (ε / (4 * (|δ| + 1))) * (|δ| + 1) = (2 / 3) * ε := by
        have : |δ| + 1 ≠ 0 := by positivity
        field_simp; ring
      linarith
    exact hint.trans_lt hlt
  have heq : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      (∑' n : ℕ, (-1 : ℝ)^n * r^(n + 1) * sin (2 * ((n : ℝ) + 1) * δ) / (2 * ((n : ℝ) + 1)^2)) =
      ∫ u in (0 : ℝ)..δ, (1 / 2) * Real.log (1 + 2 * r * cos (2 * u) + r^2) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
    exact (dampedSin_hasSum hr.1.le hr.2 δ).tsum_eq
  exact tendsto_nhds_unique h2 (h1.congr' heq)

/-- Elementary sine bound `sin x ≤ x` for `x ≥ 0`. -/
private theorem sin_le_self_elem {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x := by
  set F : ℝ → ℝ := fun t => t - sin t
  have hF' : ∀ t : ℝ, HasDerivAt F (1 - cos t) t := fun t =>
    (hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)
  have hmono : MonotoneOn F (Icc 0 x) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (fun t _ => (hF' t).continuousAt.continuousWithinAt)
      (fun t _ => (hF' t).hasDerivWithinAt)
      (fun t _ => by linarith [cos_le_one t])
  have h0le := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [F, sin_zero, sub_zero] at h0le
  linarith

/-- Elementary cosine lower bound `1 - u² / 2 ≤ cos u` for all `u : ℝ`. -/
private theorem one_sub_sq_div_two_le_cos_elem (u : ℝ) : 1 - u^2 / 2 ≤ cos u := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 1 - x^2 / 2 ≤ cos x := by
    intro x hx
    set F : ℝ → ℝ := fun t => cos t - (1 - t^2 / 2)
    have hF' : ∀ t : ℝ, HasDerivAt F (t - sin t) t := fun t => by
      have hd1 := Real.hasDerivAt_cos t
      have hd2 : HasDerivAt (fun w => 1 - w^2 / 2) (-t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id' t).pow 2).div_const 2) using 1
        ring
      convert hd1.sub hd2 using 1; ring
    have hmono : MonotoneOn F (Icc 0 x) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
        (fun t _ => (hF' t).continuousAt.continuousWithinAt)
        (fun t _ => (hF' t).hasDerivWithinAt)
        (fun t ht => by
          have ht0 : 0 ≤ t := (interior_subset ht).1
          linarith [sin_le_self_elem ht0])
    have h0le := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    dsimp only [F] at h0le
    simp only [cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, sub_self] at h0le
    linarith
  have := hnonneg |u| (abs_nonneg u)
  rwa [sq_abs, Real.cos_abs] at this

/-- Self-contained proof of `π < 4` via `cos 2 ≤ -1/3 < 0`. -/
private theorem pi_lt_four_elem : π < 4 := by
  have hsin_ge : ∀ x : ℝ, 0 ≤ x → x - x^3 / 6 ≤ sin x := by
    intro x hx
    set F : ℝ → ℝ := fun t => sin t - (t - t^3 / 6)
    have hF' : ∀ t : ℝ, HasDerivAt F (cos t - (1 - t^2 / 2)) t := fun t => by
      have hd2 : HasDerivAt (fun w => w - w^3 / 6) (1 - t^2 / 2) t := by
        convert (hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 6) using 1; ring
      exact (Real.hasDerivAt_sin t).sub hd2
    have hmono : MonotoneOn F (Icc 0 x) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
        (fun t _ => (hF' t).continuousAt.continuousWithinAt)
        (fun t _ => (hF' t).hasDerivWithinAt)
        (fun t _ => by linarith [one_sub_sq_div_two_le_cos_elem t])
    have h0le := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    dsimp only [F] at h0le
    simp only [sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h0le
    linarith
  have hcos_le : ∀ x : ℝ, 0 ≤ x → cos x ≤ 1 - x^2 / 2 + x^4 / 24 := by
    intro x hx
    set F : ℝ → ℝ := fun t => (1 - t^2 / 2 + t^4 / 24) - cos t
    have hF' : ∀ t : ℝ, HasDerivAt F (sin t - (t - t^3 / 6)) t := fun t => by
      have hd1 : HasDerivAt (fun w => 1 - w^2 / 2 + w^4 / 24) (-t + t^3 / 6) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id' t).pow 2).div_const 2)).add
          (((hasDerivAt_id' t).pow 4).div_const 24) using 1; ring
      convert hd1.sub (Real.hasDerivAt_cos t) using 1; ring
    have hmono : MonotoneOn F (Icc 0 x) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
        (fun t _ => (hF' t).continuousAt.continuousWithinAt)
        (fun t _ => (hF' t).hasDerivWithinAt)
        (fun t ht => by linarith [hsin_ge t (interior_subset ht).1])
    have h0le := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    dsimp only [F] at h0le
    simp only [cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
      zero_div, sub_zero, add_zero, sub_self] at h0le
    linarith
  have hcos2 : cos 2 < 0 := by
    have := hcos_le 2 (by norm_num)
    norm_num at this
    linarith
  by_contra hge
  push_neg at hge
  have hpos2 : 0 ≤ cos 2 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  linarith

/-- Quantitative error bound `|∫_0^δ log(2 cos u) du / δ - log 2| ≤ δ² / 3`
for all `0 < |δ| ≤ π/4`. -/
theorem adjacent_imag_bound {δ : ℝ} (h0 : δ ≠ 0) (hδ : |δ| ≤ π / 4) :
    |(∫ u in (0 : ℝ)..δ, Real.log (2 * cos u)) / δ - Real.log 2| ≤ δ^2 / 3 := by
  have hpi4 : π / 4 < 1 := by linarith [pi_lt_four_elem]
  have hcos : ∀ u ∈ uIcc (0 : ℝ) δ, (1 / 2 : ℝ) ≤ cos u ∧ 1 - u^2 / 2 ≤ cos u ∧ cos u ≤ 1 := by
    intro u hu
    have hu_abs : |u| ≤ π / 4 := by
      rcases le_total 0 δ with h | h
      · rw [uIcc_of_le h] at hu
        rw [abs_of_nonneg hu.1]
        have hδ' : δ ≤ π / 4 := by rwa [abs_of_nonneg h] at hδ
        linarith [hu.2]
      · rw [uIcc_of_ge h] at hu
        rw [abs_of_nonpos hu.2]
        have hδ' : -δ ≤ π / 4 := by rwa [abs_of_nonpos h] at hδ
        linarith [hu.1]
    have hq : 1 - u^2 / 2 ≤ cos u := one_sub_sq_div_two_le_cos_elem u
    have hu2 : u^2 ≤ 1 := by
      have : |u| ≤ 1 := hu_abs.trans hpi4.le
      nlinarith [sq_abs u, abs_nonneg u]
    exact ⟨by linarith, hq, cos_le_one u⟩
  have hcont : ContinuousOn (fun u : ℝ => Real.log (cos u)) (uIcc 0 δ) := by
    refine ContinuousOn.log Real.continuous_cos.continuousOn ?_
    intro u hu; linarith [(hcos u hu).1]
  have hsplit : (∫ u in (0 : ℝ)..δ, Real.log (2 * cos u)) / δ - Real.log 2 =
      (∫ u in (0 : ℝ)..δ, Real.log (cos u)) / δ := by
    have heq : EqOn (fun u => Real.log (2 * cos u)) (fun u => Real.log 2 + Real.log (cos u)) (uIcc 0 δ) := by
      intro u hu
      exact Real.log_mul (by norm_num) (by linarith [(hcos u hu).1])
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_add intervalIntegrable_const hcont.intervalIntegrable,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, add_div,
      mul_div_cancel_left₀ _ h0, add_sub_cancel_left]
  rw [hsplit, abs_div]
  have hpt : ∀ u ∈ uIcc (0 : ℝ) δ, -u^2 ≤ Real.log (cos u) ∧ Real.log (cos u) ≤ 0 := by
    intro u hu
    obtain ⟨hc_half, hc_quad, hc_one⟩ := hcos u hu
    have hle0 : Real.log (cos u) ≤ 0 := Real.log_nonpos (by linarith) hc_one
    have h1 : 1 - (cos u)⁻¹ ≤ Real.log (cos u) := Real.one_sub_inv_le_log_of_pos (by linarith)
    have h2 : (cos u)⁻¹ - 1 ≤ u^2 := by
      have hcpos : 0 < cos u := by linarith
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' hcpos]
      nlinarith
    exact ⟨by linarith, hle0⟩
  -- Extend `log (cos u)` continuously to all of `ℝ` via `max (1/2) (cos u)` so FTC applies everywhere.
  have hbound_int : |∫ u in (0 : ℝ)..δ, Real.log (cos u)| ≤ |δ|^3 / 3 := by
    set fext : ℝ → ℝ := fun u => Real.log (max (1 / 2) (cos u))
    have hfext : Continuous fext :=
      (continuous_const.max Real.continuous_cos).log (fun u =>
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)).ne')
    have hfext_eq : EqOn (fun u => Real.log (cos u)) fext (uIcc 0 δ) := by
      intro u hu
      dsimp only [fext]
      rw [max_eq_right (hcos u hu).1]
    rw [intervalIntegral.integral_congr hfext_eq]
    set G : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, fext u
    set H : ℝ → ℝ := fun t => t^3 / 3 + G t
    have hG_deriv : ∀ t : ℝ, HasDerivAt G (fext t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hfext.intervalIntegrable 0 t)
        (hfext.stronglyMeasurableAtFilter _ _) hfext.continuousAt
    have hH_deriv : ∀ t : ℝ, HasDerivAt H (t^2 + fext t) t := fun t => by
      have hp : HasDerivAt (fun w => w^3 / 3) (t^2) t := by
        convert ((hasDerivAt_id' t).pow 3).div_const 3 using 1; ring
      exact hp.add (hG_deriv t)
    have hG_anti : AntitoneOn G (uIcc 0 δ) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_uIcc 0 δ)
        (fun t _ => (hG_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hG_deriv t).hasDerivWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [← hfext_eq ht']; exact (hpt t ht').2)
    have hH_mono : MonotoneOn H (uIcc 0 δ) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_uIcc 0 δ)
        (fun t _ => (hH_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hH_deriv t).hasDerivWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [← hfext_eq ht']; linarith [(hpt t ht').1])
    have hG0 : G 0 = 0 := by simp [G]
    have hH0 : H 0 = 0 := by simp [H, G]
    rcases le_total 0 δ with h | h
    · have h1 : G δ ≤ 0 := hG0 ▸ hG_anti left_mem_uIcc right_mem_uIcc h
      have h2 : 0 ≤ δ^3 / 3 + G δ := hH0 ▸ hH_mono left_mem_uIcc right_mem_uIcc h
      rw [abs_of_nonneg h, abs_of_nonpos h1]; linarith
    · have h1 : 0 ≤ G δ := hG0 ▸ hG_anti right_mem_uIcc left_mem_uIcc h
      have h2 : δ^3 / 3 + G δ ≤ 0 := hH0 ▸ hH_mono right_mem_uIcc left_mem_uIcc h
      rw [abs_of_nonpos h, abs_of_nonneg h1]
      have : (-δ)^3 = -(δ^3) := by ring
      linarith
  calc _ ≤ (|δ|^3 / 3) / |δ| := div_le_div_of_nonneg_right hbound_int (abs_nonneg δ)
    _ = δ^2 / 3 := by
        have hda : |δ| ≠ 0 := abs_ne_zero.mpr h0
        rw [show |δ|^3 = |δ|^2 * |δ| by ring, sq_abs]
        field_simp

/-- **Non-echo imaginary bound:** for any shift `τ ∈ (0, π)` and step `δ` with
`c := min(sin(τ - |δ|), sin(τ + |δ|)) > 0` (i.e. `[τ - |δ|, τ + |δ|] ⊂ (0, π)`),
`|∑_{k≥1} sin²(kδ) sin(2kτ) / k²| ≤ (4 / c) δ²` (`O(δ²)`). -/
theorem nonecho_imag_bound {τ δ c : ℝ} (hc : 0 < c)
    (hsin : ∀ x ∈ Icc (τ - |δ|) (τ + |δ|), c ≤ sin x) :
    |∑' n : ℕ, sin (((n : ℝ) + 1) * δ)^2 * sin (2 * ((n : ℝ) + 1) * τ) / ((n : ℝ) + 1)^2| ≤
      (4 / c) * δ^2 := by
  -- Express as `1/4 * (2 f(τ) - f(τ+δ) - f(τ-δ))` where `f(x) = ∑ sin(2kx)/k²`.
  have hfn : ∀ x, Summable (fun n : ℕ => sin (2 * ((n : ℝ) + 1) * x) / ((n : ℝ) + 1)^2) :=
    fun x => summable_div_sq (C := 1) (fun _ => abs_sin_le_one _)
  have hdiff_eq : (∑' n : ℕ, sin (((n : ℝ) + 1) * δ)^2 * sin (2 * ((n : ℝ) + 1) * τ) / ((n : ℝ) + 1)^2) =
      (1 / 4) * (2 * (∑' n : ℕ, sin (2 * ((n : ℝ) + 1) * τ) / ((n : ℝ) + 1)^2) -
        (∑' n : ℕ, sin (2 * ((n : ℝ) + 1) * (τ + δ)) / ((n : ℝ) + 1)^2) -
        (∑' n : ℕ, sin (2 * ((n : ℝ) + 1) * (τ - δ)) / ((n : ℝ) + 1)^2)) := by
    have hsum := ((((hfn τ).hasSum.mul_left 2).sub (hfn (τ + δ)).hasSum).sub
      (hfn (τ - δ)).hasSum).mul_left (1 / 4)
    refine HasSum.tsum_eq ?_
    convert hsum using 1
    funext n
    set x := ((n : ℝ) + 1) * δ
    set y := ((n : ℝ) + 1) * τ
    have htrig : sin x^2 * sin (2 * y) =
        (1 / 4) * (2 * sin (2 * y) - sin (2 * (y + x)) - sin (2 * (y - x))) := by
      have h2 : sin (2 * (y + x)) = sin (2 * y) * cos (2 * x) + cos (2 * y) * sin (2 * x) := by
        rw [mul_add, Real.sin_add]
      have h3 : sin (2 * (y - x)) = sin (2 * y) * cos (2 * x) - cos (2 * y) * sin (2 * x) := by
        rw [mul_sub, Real.sin_sub]
      rw [sin_sq_eq_half_sub x, h2, h3]; ring
    have ha : 2 * ((n : ℝ) + 1) * (τ + δ) = 2 * (y + x) := by dsimp only [x, y]; ring
    have hb : 2 * ((n : ℝ) + 1) * (τ - δ) = 2 * (y - x) := by dsimp only [x, y]; ring
    have hy : 2 * ((n : ℝ) + 1) * τ = 2 * y := by dsimp only [y]; ring
    rw [ha, hb, hy, htrig]; ring
  rw [hdiff_eq]
  -- Prove uniform second-difference bound for damped partial sums `U_N(r, x)` (`r ∈ [1/2, 1)`).
  have hUn : ∀ (N : ℕ) {r : ℝ}, 1 / 2 ≤ r → r < 1 →
      let U : ℝ → ℝ := fun x => ∑ n ∈ range N, r^(n + 1) * sin (2 * ((n : ℝ) + 1) * x) / ((n : ℝ) + 1)^2
      |2 * U τ - U (τ + δ) - U (τ - δ)| ≤ (16 / c) * δ^2 := by
    intro N r hr0 hr1 U
    set dU : ℝ → ℝ := fun x => ∑ n ∈ range N, 2 * r^(n + 1) * cos (2 * ((n : ℝ) + 1) * x) / ((n : ℝ) + 1)
    set ddU : ℝ → ℝ := fun x => ∑ n ∈ range N, -(4 * r^(n + 1) * sin (2 * ((n : ℝ) + 1) * x))
    have hU' : ∀ x, HasDerivAt U (dU x) x := fun x => by
      dsimp only [U, dU]
      refine HasDerivAt.fun_sum fun n _ => ?_
      have hs : HasDerivAt (fun w => sin (2 * ((n : ℝ) + 1) * w))
          (cos (2 * ((n : ℝ) + 1) * x) * (2 * ((n : ℝ) + 1))) x := by
        simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (2 * ((n : ℝ) + 1))).sin
      convert (hs.const_mul (r^(n + 1))).div_const (((n : ℝ) + 1)^2) using 1
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp
    have hdU' : ∀ x, HasDerivAt dU (ddU x) x := fun x => by
      dsimp only [dU, ddU]
      refine HasDerivAt.fun_sum fun n _ => ?_
      have hc' : HasDerivAt (fun w => cos (2 * ((n : ℝ) + 1) * w))
          (-sin (2 * ((n : ℝ) + 1) * x) * (2 * ((n : ℝ) + 1))) x := by
        simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (2 * ((n : ℝ) + 1))).cos
      convert (hc'.const_mul (2 * r^(n + 1))).div_const ((n : ℝ) + 1) using 1
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp; ring
    have hdd_bound : ∀ x ∈ Icc (τ - |δ|) (τ + |δ|), ‖ddU x‖ ≤ 8 / c := by
      intro x hx
      have hsx : c ≤ sin x := hsin x hx
      set w : ℂ := (r : ℂ) * Complex.exp (((2 * x : ℝ) : ℂ) * I)
      have hwn : ‖w‖ = r := by
        dsimp only [w]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have h1mw : c ≤ ‖1 - w‖ := by
        have hnsq : ‖1 - w‖^2 = (1 - r)^2 + 4 * r * (sin x)^2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          dsimp only [w]
          simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
            Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
            Complex.exp_ofReal_mul_I_im]
          have h1 := cos_sq_add_sin_sq (2 * x)
          have h2 : cos (2 * x) = 1 - 2 * sin x^2 := by
            linarith [Real.cos_two_mul' x, cos_sq_add_sin_sq x]
          nlinarith
        have hge : c^2 ≤ ‖1 - w‖^2 := by
          rw [hnsq]
          have : c^2 ≤ (sin x)^2 := pow_le_pow_left₀ hc.le hsx 2
          nlinarith [sq_nonneg (1 - r)]
        exact le_of_sq_le_sq hge (norm_nonneg _)
      have h1mw_ne : 1 - w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hsum_w : (∑ n ∈ range N, w^(n + 1)) = w * (1 - w^N) / (1 - w) := by
        have hg := geom_sum_mul_neg w N
        have h1 : (∑ n ∈ range N, w^(n + 1)) = w * (∑ n ∈ range N, w^n) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; rw [pow_succ']
        rw [h1, eq_div_of_mul_eq h1mw_ne hg]; ring
      have hdd_eq : ddU x = -4 * (∑ n ∈ range N, w^(n + 1)).im := by
        dsimp only [ddU]
        rw [Complex.im_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n _
        dsimp only [w]
        rw [mul_pow, ← Complex.exp_nat_mul]
        have he : ((r : ℂ)^(n + 1) * Complex.exp (((n + 1 : ℕ) : ℂ) * (((2 * x : ℝ) : ℂ) * I))).im =
            r^(n + 1) * sin (2 * ((n : ℝ) + 1) * x) := by
          have : (((n + 1 : ℕ) : ℂ) * (((2 * x : ℝ) : ℂ) * I)) =
              (((2 * ((n : ℝ) + 1) * x : ℝ) : ℂ) * I) := by push_cast; ring
          rw [this, ← Complex.ofReal_pow, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        rw [he]; ring
      rw [Real.norm_eq_abs, hdd_eq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), hsum_w]
      have him := Complex.abs_im_le_norm (w * (1 - w^N) / (1 - w))
      rw [norm_div, norm_mul, hwn] at him
      have hnum : r * ‖1 - w^N‖ ≤ 2 := by
        have h1 : ‖1 - w^N‖ ≤ 1 + r^N := by
          calc ‖1 - w^N‖ ≤ ‖(1 : ℂ)‖ + ‖w^N‖ := norm_sub_le _ _
            _ = 1 + r^N := by rw [norm_one, norm_pow, hwn]
        have hrN : r^N ≤ 1 := pow_le_one₀ (by linarith) hr1.le
        nlinarith
      calc 4 * |(w * (1 - w^N) / (1 - w)).im|
          ≤ 4 * (r * ‖1 - w^N‖ / ‖1 - w‖) := by gcongr
        _ ≤ 4 * (2 / c) := by gcongr
        _ = 8 / c := by ring
    -- Apply MVT to `g(t) = U(τ + t) + U(τ - t) - 2 U(τ)` on `[0, |δ|]`.
    set g : ℝ → ℝ := fun t => U (τ + t) + U (τ - t) - 2 * U τ
    have hg' : ∀ t, HasDerivAt g (dU (τ + t) - dU (τ - t)) t := fun t => by
      have h1 : HasDerivAt (fun w => U (τ + w)) (dU (τ + t)) t := by
        simpa using (hU' (τ + t)).comp t ((hasDerivAt_id' t).const_add τ)
      have h2 : HasDerivAt (fun w => U (τ - w)) (-dU (τ - t)) t := by
        simpa using (hU' (τ - t)).comp t ((hasDerivAt_id' t).const_sub τ)
      convert (h1.add h2).sub (hasDerivAt_const t (2 * U τ)) using 1; ring
    have hgd_bound : ∀ t ∈ Icc (0 : ℝ) |δ|, ‖dU (τ + t) - dU (τ - t)‖ ≤ (16 / c) * |δ| := by
      intro t ht
      have h1 : τ - t ∈ Icc (τ - |δ|) (τ + |δ|) := ⟨by linarith [ht.2], by linarith [ht.1, abs_nonneg δ]⟩
      have h2 : τ + t ∈ Icc (τ - |δ|) (τ + |δ|) := ⟨by linarith [ht.1, abs_nonneg δ], by linarith [ht.2]⟩
      have hmvt := (convex_Icc (τ - |δ|) (τ + |δ|)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ => (hdU' x).hasDerivWithinAt) hdd_bound h1 h2
      rw [Real.norm_eq_abs] at hmvt
      calc ‖dU (τ + t) - dU (τ - t)‖
          ≤ (8 / c) * |(τ + t) - (τ - t)| := hmvt
        _ = (8 / c) * (2 * t) := by rw [show (τ + t) - (τ - t) = 2 * t by ring, abs_of_nonneg (by linarith [ht.1])]
        _ ≤ (8 / c) * (2 * |δ|) := by gcongr; exact ht.2
        _ = (16 / c) * |δ| := by ring
    have hmvt_g := (convex_Icc (0 : ℝ) |δ|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hg' t).hasDerivWithinAt) hgd_bound ⟨le_rfl, abs_nonneg δ⟩ ⟨abs_nonneg δ, le_rfl⟩
    have hg0 : g 0 = 0 := by simp [g]; ring
    have hg_eq : |g (|δ|)| = |2 * U τ - U (τ + δ) - U (τ - δ)| := by
      dsimp only [g]
      rcases le_total 0 δ with h | h
      · rw [abs_of_nonneg h, ← abs_neg]; congr 1; ring
      · rw [abs_of_nonpos h, ← abs_neg]; congr 1; ring
    rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_abs, hg_eq] at hmvt_g
    calc _ ≤ (16 / c) * |δ| * |δ| := hmvt_g
      _ = (16 / c) * δ^2 := by rw [mul_assoc, ← sq, sq_abs]
  -- Pass `N → ∞`, then `r ↑ 1`.
  have hUr : ∀ {r : ℝ}, 1 / 2 ≤ r → r < 1 →
      let F : ℝ → ℝ := fun x => ∑' n : ℕ, r^(n + 1) * sin (2 * ((n : ℝ) + 1) * x) / ((n : ℝ) + 1)^2
      |2 * F τ - F (τ + δ) - F (τ - δ)| ≤ (16 / c) * δ^2 := by
    intro r hr0 hr1 F
    have hsum_r : ∀ x, Summable (fun n : ℕ => r^(n + 1) * sin (2 * ((n : ℝ) + 1) * x) / ((n : ℝ) + 1)^2) := by
      intro x
      apply summable_div_sq (C := 1); intro n
      rw [abs_mul, abs_of_pos (pow_pos (by linarith) _)]
      calc r^(n + 1) * |sin (2 * ((n : ℝ) + 1) * x)| ≤ 1 * 1 :=
            mul_le_mul (pow_le_one₀ (by linarith) hr1.le) (abs_sin_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have htend : Tendsto (fun N : ℕ =>
        |2 * (∑ n ∈ range N, r^(n + 1) * sin (2 * ((n : ℝ) + 1) * τ) / ((n : ℝ) + 1)^2) -
          (∑ n ∈ range N, r^(n + 1) * sin (2 * ((n : ℝ) + 1) * (τ + δ)) / ((n : ℝ) + 1)^2) -
          (∑ n ∈ range N, r^(n + 1) * sin (2 * ((n : ℝ) + 1) * (τ - δ)) / ((n : ℝ) + 1)^2)|)
        atTop (𝓝 |2 * F τ - F (τ + δ) - F (τ - δ)|) :=
      ((((((hsum_r τ).hasSum.tendsto_sum_nat.const_mul 2).sub
        (hsum_r (τ + δ)).hasSum.tendsto_sum_nat).sub
        (hsum_r (τ - δ)).hasSum.tendsto_sum_nat)).abs)
    exact le_of_tendsto htend (Eventually.of_forall fun N => hUn N hr0 hr1)
  have hlim_x : ∀ x, Tendsto (fun r : ℝ =>
      ∑' n : ℕ, r^(n + 1) * sin (2 * ((n : ℝ) + 1) * x) / ((n : ℝ) + 1)^2)
      (𝓝[<] 1) (𝓝 (∑' n : ℕ, sin (2 * ((n : ℝ) + 1) * x) / ((n : ℝ) + 1)^2)) := by
    intro x
    refine tendsto_tsum_of_bound inverse_power.summable (fun n => ?_) ?_
    · have hc' : Continuous (fun r : ℝ => r^(n + 1) * sin (2 * ((n : ℝ) + 1) * x) / ((n : ℝ) + 1)^2) := by
        fun_prop
      simpa using (hc'.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr n
      rw [abs_div, abs_mul, abs_of_pos (pow_pos hr.1 _),
        abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)^2)]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul (pow_le_one₀ hr.1.le hr.2.le) (abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
        (by positivity)
  have htend_r := ((((hlim_x τ).const_mul 2).sub (hlim_x (τ + δ))).sub (hlim_x (τ - δ))).abs
  have hle16 : |2 * (∑' n : ℕ, sin (2 * ((n : ℝ) + 1) * τ) / ((n : ℝ) + 1)^2) -
      (∑' n : ℕ, sin (2 * ((n : ℝ) + 1) * (τ + δ)) / ((n : ℝ) + 1)^2) -
      (∑' n : ℕ, sin (2 * ((n : ℝ) + 1) * (τ - δ)) / ((n : ℝ) + 1)^2)| ≤ (16 / c) * δ^2 := by
    refine le_of_tendsto htend_r ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    exact hUr hr.1.le hr.2
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  calc _ ≤ (1 / 4) * ((16 / c) * δ^2) := by gcongr
    _ = (4 / c) * δ^2 := by ring

end ModularTime.Gowdy.Metric
