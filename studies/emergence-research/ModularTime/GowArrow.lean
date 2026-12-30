import ModularTime.GowKernelSum
import ModularTime.GowPulseError

noncomputable section
namespace ModularTime.Gowdy.Metric
open Real Set Filter
open Complex (I)
open scoped Topology
set_option maxHeartbeats 1200000

/-!
# Quantum commutator order-reading, topological echo chronometry, and elapsed width

Lifts the exact Fourier identities of `GowKernelSum` to arbitrary complex
pair-amplitude sequences `x_n, y_n` obeying the `GowdyFrozen` short-interval
error envelope up to an arbitrary unit-modulus per-mode base phase `c_n`
(`‖c_n‖ = 1`, e.g. `c_k = e^{2 i k (t - s)}` in Gowdy):
`‖x_n - c_n * u_n‖ ≤ C₁ |δ| / (n+1)`, `‖y_n - c_n * v_n‖ ≤ C₂ |δ| / (n+1)`:

1. **Complex cross-correlation perturbation (`inner_comparison`, `perturbed_ratio_limit`, `perturbed_ratio_limit_phased`):**
   `|∑ x̄_n y_n - ∑ ū_n v_n| ≤ √U √E₂ + √V √E₁ + √(E₁ E₂)` = `O(|δ|^{3/2})`,
   transferring all frozen ratio limits to perturbed sequences even with a
   mode-dependent base phase `c_n`.
2. **Universal adjacent commutator constant (`adjacent_arrow_limit`):**
   For equal-width consecutive short intervals `[t, t+δ]` and `[t+δ, t+2δ]`,
   the real (symmetrized) ratio vanishes while the imaginary (quantum
   commutator) ratio converges to `sign(δ) * (2 log 2 / π)`, reading the
   direction of area change relative to the fixed symplectic orientation.
3. **Gain-free, spectrometer-free equal-width topological echo (`echo_limit`, `echo_area_recovery`, `echo_direction`):**
   For equal-area-width intervals aligned at shift `τ = m π` (`t + m π > 0`),
   the cross-correlation ratio converges to `t / (t + m π)`, recovering
   `t = π ρ₁ / (1 - ρ₁)` with NO low-mode cutoff and NO gain calibration.
4. **Non-echo vanishing for all `τ ∉ πℤ` (`nonecho_limit`, `nonecho_limit_all`):**
   For every `τ ∉ πℤ` with `t + τ > 0`, the short-interval cross-correlation
   ratio tends to `0`, making the topological echo peaks self-locating.
5. **Elapsed interval width identity (`elapsed_width_identity`):**
   Algebraic cancellation between the low-band quadratic variance
   `W_N ~ N δ² / (16 π² t²)` and the full-band linear cusp `V ~ |δ| / (32 π t²)`
   gives `π W_N / (2 N V) = |δ|`.
-/

/-- Complex inner-product perturbation inequality via Cauchy–Schwarz:
if `∑ ‖u_n‖² = U`, `∑ ‖v_n‖² = V`, `‖x_n - u_n‖ ≤ e₁ n` (`∑ e₁² = E₁`),
`‖y_n - v_n‖ ≤ e₂ n` (`∑ e₂² = E₂`), then
`‖∑ star(x_n) y_n - ∑ star(u_n) v_n‖ ≤ √U √E₂ + √V √E₁ + √E₁ √E₂`. -/
theorem inner_comparison {x y u v : ℕ → ℂ} {e₁ e₂ : ℕ → ℝ} {I J : ℂ} {U V E₁ E₂ : ℝ}
    (hI : HasSum (fun n => star (x n) * y n) I)
    (hJ : HasSum (fun n => star (u n) * v n) J)
    (hU : HasSum (fun n => ‖u n‖^2) U)
    (hV : HasSum (fun n => ‖v n‖^2) V)
    (hE₁ : HasSum (fun n => (e₁ n)^2) E₁)
    (hE₂ : HasSum (fun n => (e₂ n)^2) E₂)
    (dx : ∀ n, ‖x n - u n‖ ≤ e₁ n)
    (dy : ∀ n, ‖y n - v n‖ ≤ e₂ n) :
    ‖I - J‖ ≤ √U * √E₂ + √V * √E₁ + √E₁ * √E₂ := by
  have hU_nn : 0 ≤ U := ge_of_tendsto' hU.tendsto_sum_nat (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hV_nn : 0 ≤ V := ge_of_tendsto' hV.tendsto_sum_nat (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hE1_nn : 0 ≤ E₁ := ge_of_tendsto' hE₁.tendsto_sum_nat (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hE2_nn : 0 ≤ E₂ := ge_of_tendsto' hE₂.tendsto_sum_nat (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have htend : Tendsto (fun N => ‖∑ n ∈ Finset.range N, (star (x n) * y n - star (u n) * v n)‖)
      atTop (𝓝 ‖I - J‖) := (hI.sub hJ).tendsto_sum_nat.norm
  apply le_of_tendsto htend
  refine Eventually.of_forall fun N => ?_
  have hsplit : ∑ n ∈ Finset.range N, (star (x n) * y n - star (u n) * v n) =
      (∑ n ∈ Finset.range N, star (u n) * (y n - v n)) +
      (∑ n ∈ Finset.range N, star (x n - u n) * v n) +
      (∑ n ∈ Finset.range N, star (x n - u n) * (y n - v n)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n _
    rw [star_sub]; ring
  rw [hsplit]
  have hpart : ∀ (a b : ℕ → ℂ) (A B : ℝ) (f g : ℕ → ℝ),
      (∀ n, ‖a n‖ ≤ f n) → (∀ n, ‖b n‖ ≤ g n) →
      (∑ n ∈ Finset.range N, (f n)^2 ≤ A) → (∑ n ∈ Finset.range N, (g n)^2 ≤ B) →
      ‖∑ n ∈ Finset.range N, a n * b n‖ ≤ √A * √B := by
    intro a b A B f g ha hb hA hB
    have h1 : ‖∑ n ∈ Finset.range N, a n * b n‖ ≤ ∑ n ∈ Finset.range N, f n * g n := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (ha n) (hb n) (norm_nonneg _) ((norm_nonneg _).trans (ha n))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) f g
    have hsq : (‖∑ n ∈ Finset.range N, a n * b n‖)^2 ≤ A * B := by
      calc _ ≤ (∑ n ∈ Finset.range N, f n * g n)^2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (∑ n ∈ Finset.range N, (f n)^2) * (∑ n ∈ Finset.range N, (g n)^2) := hcs
        _ ≤ A * B := mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hA)
    have hAnn : 0 ≤ A := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hA
    rw [← Real.sqrt_mul hAnn]
    exact Real.le_sqrt_of_sq_le hsq
  have hU_le : ∑ n ∈ Finset.range N, ‖u n‖^2 ≤ U :=
    hU.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _) |>.trans_eq hU.tsum_eq
  have hV_le : ∑ n ∈ Finset.range N, ‖v n‖^2 ≤ V :=
    hV.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _) |>.trans_eq hV.tsum_eq
  have hE1_le : ∑ n ∈ Finset.range N, (e₁ n)^2 ≤ E₁ :=
    hE₁.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _) |>.trans_eq hE₁.tsum_eq
  have hE2_le : ∑ n ∈ Finset.range N, (e₂ n)^2 ≤ E₂ :=
    hE₂.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _) |>.trans_eq hE₂.tsum_eq
  have hp1 := hpart (fun n => star (u n)) (fun n => y n - v n) U E₂ (fun n => ‖u n‖) e₂
    (fun n => by rw [norm_star]) dy hU_le hE2_le
  have hp2 := hpart (fun n => star (x n - u n)) v E₁ V e₁ (fun n => ‖v n‖)
    (fun n => by rw [norm_star]; exact dx n) (fun _ => le_rfl) hE1_le hV_le
  have hp3 := hpart (fun n => star (x n - u n)) (fun n => y n - v n) E₁ E₂ e₁ e₂
    (fun n => by rw [norm_star]; exact dx n) dy hE1_le hE2_le
  calc ‖(∑ n ∈ Finset.range N, star (u n) * (y n - v n)) +
        (∑ n ∈ Finset.range N, star (x n - u n) * v n) +
        (∑ n ∈ Finset.range N, star (x n - u n) * (y n - v n))‖
      ≤ ‖(∑ n ∈ Finset.range N, star (u n) * (y n - v n)) +
          (∑ n ∈ Finset.range N, star (x n - u n) * v n)‖ +
        ‖∑ n ∈ Finset.range N, star (x n - u n) * (y n - v n)‖ := norm_add_le _ _
    _ ≤ ‖∑ n ∈ Finset.range N, star (u n) * (y n - v n)‖ +
        ‖∑ n ∈ Finset.range N, star (x n - u n) * v n‖ +
        ‖∑ n ∈ Finset.range N, star (x n - u n) * (y n - v n)‖ := by
        linarith [norm_add_le (∑ n ∈ Finset.range N, star (u n) * (y n - v n))
          (∑ n ∈ Finset.range N, star (x n - u n) * v n)]
    _ ≤ √U * √E₂ + √E₁ * √V + √E₁ * √E₂ := by linarith
    _ = √U * √E₂ + √V * √E₁ + √E₁ * √E₂ := by ring

/-- Euler's formula for real arguments. -/
private theorem exp_ofReal_I (x : ℝ) :
    Complex.exp ((x : ℂ) * I) = (cos x : ℂ) + (sin x : ℂ) * I := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Reference frozen pair amplitude on `[t + τ, t + τ + δ]` (with common base
phase dropped since `|X(t)| = 1` in the frozen model). -/
def shiftedAmp (t τ δ : ℝ) (n : ℕ) : ℂ :=
  (1 - Complex.exp (((2 * ((n : ℝ) + 1) * δ : ℝ) : ℂ) * I)) *
    Complex.exp (((2 * ((n : ℝ) + 1) * τ : ℝ) : ℂ) * I) /
    (8 * (((n : ℝ) + 1) : ℂ) * ((t + τ : ℝ) : ℂ))

theorem shiftedAmp_norm {t τ δ : ℝ} (ht : 0 < t + τ) (n : ℕ) :
    ‖shiftedAmp t τ δ n‖ = amplitude (t + τ) δ n := by
  unfold shiftedAmp amplitude
  have h1 : 1 - Complex.exp (((2 * ((n : ℝ) + 1) * δ : ℝ) : ℂ) * I) =
      -2 * Complex.exp (((((n : ℝ) + 1) * δ : ℝ) : ℂ) * I) *
        ((sin (((n : ℝ) + 1) * δ) : ℝ) : ℂ) * I := by
    set θ := ((n : ℝ) + 1) * δ
    have h2 : (((2 * ((n : ℝ) + 1) * δ : ℝ) : ℂ) * I) = 2 * (((θ : ℝ) : ℂ) * I) := by
      dsimp only [θ]; push_cast; ring
    rw [h2, show (2 : ℂ) * (((θ : ℝ) : ℂ) * I) = (((θ : ℝ) : ℂ) * I) + (((θ : ℝ) : ℂ) * I) by ring,
      Complex.exp_add]
    have ha : Complex.exp (((θ : ℝ) : ℂ) * I) * Complex.exp (((-θ : ℝ) : ℂ) * I) = 1 := by
      rw [← Complex.exp_add]; simp
    have hb : Complex.exp (((-θ : ℝ) : ℂ) * I) - Complex.exp (((θ : ℝ) : ℂ) * I) =
        -2 * ((sin θ : ℝ) : ℂ) * I := by
      rw [exp_ofReal_I (-θ), exp_ofReal_I θ, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    linear_combination -ha + Complex.exp (((θ : ℝ) : ℂ) * I) * hb
  rw [norm_div, norm_mul, h1, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [show ‖(((n : ℝ) + 1) : ℂ)‖ = (n : ℝ) + 1 by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]]
  field_simp; ring

theorem shiftedAmp_inner {t τ δ : ℝ} (ht : 0 < t) (htτ : 0 < t + τ) (n : ℕ) :
    star (shiftedAmp t 0 δ n) * shiftedAmp t τ δ n =
      ((sin (((n : ℝ) + 1) * δ)^2 / (16 * ((n : ℝ) + 1)^2 * t * (t + τ)) : ℝ) : ℂ) *
        Complex.exp (((2 * ((n : ℝ) + 1) * τ : ℝ) : ℂ) * I) := by
  unfold shiftedAmp
  simp only [add_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  set z := Complex.exp (((2 * ((n : ℝ) + 1) * δ : ℝ) : ℂ) * I)
  have hstar_z : star (1 - z) * (1 - z) = ((4 * sin (((n : ℝ) + 1) * δ)^2 : ℝ) : ℂ) := by
    have hnorm : ‖1 - z‖ = 2 * |sin (((n : ℝ) + 1) * δ)| := by
      have h1 : 1 - z = -2 * Complex.exp (((((n : ℝ) + 1) * δ : ℝ) : ℂ) * I) *
          ((sin (((n : ℝ) + 1) * δ) : ℝ) : ℂ) * I := by
        dsimp only [z]
        set θ := ((n : ℝ) + 1) * δ
        have h2 : (((2 * ((n : ℝ) + 1) * δ : ℝ) : ℂ) * I) = (((θ : ℝ) : ℂ) * I) + (((θ : ℝ) : ℂ) * I) := by
          dsimp only [θ]; push_cast; ring
        rw [h2, Complex.exp_add]
        have ha : Complex.exp (((θ : ℝ) : ℂ) * I) * Complex.exp (((-θ : ℝ) : ℂ) * I) = 1 := by
          rw [← Complex.exp_add]; simp
        have hb : Complex.exp (((-θ : ℝ) : ℂ) * I) - Complex.exp (((θ : ℝ) : ℂ) * I) =
            -2 * ((sin θ : ℝ) : ℂ) * I := by
          rw [exp_ofReal_I (-θ), exp_ofReal_I θ, Real.cos_neg, Real.sin_neg]
          push_cast; ring
        linear_combination -ha + Complex.exp (((θ : ℝ) : ℂ) * I) * hb
      rw [h1, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]
    have hcsq : star (1 - z) * (1 - z) = ((‖1 - z‖^2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hcsq, hnorm, mul_pow, sq_abs]; norm_num
  have hden : star ((8 : ℂ) * (((n : ℝ) + 1) : ℂ) * (t : ℂ)) =
      (8 : ℂ) * (((n : ℝ) + 1) : ℂ) * (t : ℂ) := by
    simp
  have hstar_div : star ((1 - z) / (8 * (((n : ℝ) + 1 : ℂ)) * (t : ℂ))) =
      star (1 - z) / (8 * (((n : ℝ) + 1 : ℂ)) * (t : ℂ)) := by
    rw [star_div₀, hden]
  rw [hstar_div, div_mul_div_comm, ← mul_assoc (star (1 - z)), hstar_z]
  have hne1 : ((n : ℝ) + 1 : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hne2 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hne3 : ((t + τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htτ.ne'
  push_cast
  field_simp [hne1, hne2, hne3]
  ring

/-- **Exact adjacent quantum-commutator arrow of expansion:**
for two consecutive intervals `[t, t+δ]` and `[t+δ, t+2δ]`, the real part of the
normalized cross-correlation vanishes while the imaginary part converges to
`sign(δ) * (2 log 2 / π)` as `δ → 0` (from either direction). -/
theorem adjacent_arrow_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun δ : ℝ =>
        (∑' n : ℕ, star (shiftedAmp t 0 δ n) * shiftedAmp t δ δ n) /
          ((∑' n : ℕ, ‖shiftedAmp t 0 δ n‖^2 : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (((2 * Real.log 2 / π : ℝ) : ℂ) * I)) ∧
    Tendsto (fun δ : ℝ =>
        (∑' n : ℕ, star (shiftedAmp t 0 δ n) * shiftedAmp t δ δ n) /
          ((∑' n : ℕ, ‖shiftedAmp t 0 δ n‖^2 : ℝ) : ℂ))
      (𝓝[<] 0) (𝓝 (-(((2 * Real.log 2 / π : ℝ) : ℂ) * I))) := by
  have hcommon : ∀ (sign : ℝ) (f : Filter ℝ), (sign = 1 ∨ sign = -1) →
      (∀ᶠ δ in f, 0 < sign * δ ∧ |δ| ≤ π / 4 ∧ 0 < t + δ) →
      Tendsto (fun δ : ℝ => δ) f (𝓝 0) →
      Tendsto (fun δ : ℝ =>
          (∑' n : ℕ, star (shiftedAmp t 0 δ n) * shiftedAmp t δ δ n) /
            ((∑' n : ℕ, ‖shiftedAmp t 0 δ n‖^2 : ℝ) : ℂ))
        f (𝓝 (((sign * (2 * Real.log 2 / π) : ℝ) : ℂ) * I)) := by
    intro sign f hsign hfilt hzero
    have hlim_re : Tendsto (fun δ : ℝ => (-(δ^2 / 2) / (16 * t * (t + δ))) /
        (|δ| * (π - |δ|) / (32 * t^2))) f (𝓝 0) := by
      have ht_cont : Tendsto (fun δ : ℝ => -(t * |δ|) / ((t + δ) * (π - |δ|))) f (𝓝 0) := by
        have h1 : Tendsto (fun δ : ℝ => -(t * |δ|)) f (𝓝 (-(t * |0|))) :=
          ((hzero.abs).const_mul t).neg
        have h2 : Tendsto (fun δ : ℝ => (t + δ) * (π - |δ|)) f (𝓝 ((t + 0) * (π - |0|))) :=
          (hzero.const_add t).mul (tendsto_const_nhds.sub hzero.abs)
        have hd : (t + 0) * (π - |0|) ≠ 0 := by simp [ht.ne', pi_pos.ne']
        simpa using h1.div h2 hd
      refine ht_cont.congr' ?_
      filter_upwards [hfilt] with δ hδ
      have hd0 : δ ≠ 0 := fun e => by rw [e, mul_zero] at hδ; exact lt_irrefl 0 hδ.1
      have habs : 0 < |δ| := abs_pos.mpr hd0
      have hpi : 0 < π - |δ| := by linarith [hδ.2.1, pi_pos]
      rw [← sq_abs δ]
      field_simp [habs.ne', hpi.ne', ht.ne', hδ.2.2.ne']
      ring
    have hlim_im : Tendsto (fun δ : ℝ =>
        ((∫ u in (0 : ℝ)..δ, Real.log (2 * cos u)) / (16 * t * (t + δ))) /
          (|δ| * (π - |δ|) / (32 * t^2))) f (𝓝 (sign * (2 * Real.log 2 / π))) := by
      have hquot : Tendsto (fun δ : ℝ => (∫ u in (0 : ℝ)..δ, Real.log (2 * cos u)) / δ)
          f (𝓝 (Real.log 2)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        have hsq : Tendsto (fun δ : ℝ => δ^2 / 3) f (𝓝 0) := by
          simpa using (hzero.pow 2).div_const 3
        refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hsq
        filter_upwards [hfilt] with δ hδ
        have hd0 : δ ≠ 0 := fun e => by rw [e, mul_zero] at hδ; exact lt_irrefl 0 hδ.1
        rw [Real.dist_eq]
        exact adjacent_imag_bound hd0 hδ.2.1
      have hfac : Tendsto (fun δ : ℝ => (2 * t) / ((t + δ) * (π - |δ|))) f (𝓝 (2 / π)) := by
        have h2 : Tendsto (fun δ : ℝ => (t + δ) * (π - |δ|)) f (𝓝 ((t + 0) * (π - |0|))) :=
          (hzero.const_add t).mul (tendsto_const_nhds.sub hzero.abs)
        have hd : (t + 0) * (π - |0|) ≠ 0 := by simp [ht.ne', pi_pos.ne']
        have hr := (tendsto_const_nhds (x := 2 * t)).div h2 hd
        rw [show (2 * t) / ((t + 0) * (π - |0|)) = 2 / π by simp; field_simp [ht.ne']] at hr
        exact hr
      have hprod := (hquot.mul hfac).const_mul sign
      rw [show sign * (Real.log 2 * (2 / π)) = sign * (2 * Real.log 2 / π) by ring] at hprod
      refine hprod.congr' ?_
      filter_upwards [hfilt] with δ hδ
      have hd0 : δ ≠ 0 := fun e => by rw [e, mul_zero] at hδ; exact lt_irrefl 0 hδ.1
      have habs : 0 < |δ| := abs_pos.mpr hd0
      have hpi : 0 < π - |δ| := by linarith [hδ.2.1, pi_pos]
      have hsgn : sign * δ = |δ| := by
        rcases hsign with rfl | rfl
        · rw [one_mul]; exact (abs_of_pos (by linarith [hδ.1])).symm
        · rw [neg_one_mul]; exact (abs_of_neg (by linarith [hδ.1])).symm
      have hdsgn : δ = sign * |δ| := by
        rcases hsign with rfl | rfl
        · rw [one_mul, ← hsgn, one_mul]
        · rw [neg_one_mul, ← hsgn]; ring
      have hfactor : sign * (1 / δ * (2 * t / ((t + δ) * (π - |δ|)))) =
          1 / (16 * t * (t + δ)) / (|δ| * (π - |δ|) / (32 * t^2)) := by
        rcases hsign with rfl | rfl
        · rw [one_mul] at hdsgn
          have h1 : δ = |δ| := hdsgn
          field_simp [hd0, habs.ne', hpi.ne', ht.ne', hδ.2.2.ne']
          rw [h1, abs_abs]; ring
        · rw [neg_one_mul] at hdsgn
          field_simp [hd0, habs.ne', hpi.ne', ht.ne', hδ.2.2.ne']
          rw [hdsgn, abs_neg, abs_abs]; ring
      calc sign * ((∫ u in (0 : ℝ)..δ, Real.log (2 * cos u)) / δ * (2 * t / ((t + δ) * (π - |δ|))))
          = (∫ u in (0 : ℝ)..δ, Real.log (2 * cos u)) * (sign * (1 / δ * (2 * t / ((t + δ) * (π - |δ|))))) := by
            field_simp [hd0, hpi.ne', hδ.2.2.ne']
        _ = (∫ u in (0 : ℝ)..δ, Real.log (2 * cos u)) * (1 / (16 * t * (t + δ)) / (|δ| * (π - |δ|) / (32 * t^2))) := by
            rw [hfactor]
        _ = (∫ u in (0 : ℝ)..δ, Real.log (2 * cos u)) / (16 * t * (t + δ)) / (|δ| * (π - |δ|) / (32 * t^2)) := by
            field_simp [habs.ne', hpi.ne', ht.ne', hδ.2.2.ne']
    have hlim_c : Tendsto (fun δ : ℝ =>
        (((-(δ^2 / 2) / (16 * t * (t + δ))) / (|δ| * (π - |δ|) / (32 * t^2)) : ℝ) : ℂ) +
        ((((∫ u in (0 : ℝ)..δ, Real.log (2 * cos u)) / (16 * t * (t + δ))) /
          (|δ| * (π - |δ|) / (32 * t^2)) : ℝ) : ℂ) * I)
        f (𝓝 (((sign * (2 * Real.log 2 / π) : ℝ) : ℂ) * I)) := by
      have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_re
      have h2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_im).mul_const I
      simpa only [Function.comp_def, Complex.ofReal_zero, zero_add] using h1.add h2
    refine hlim_c.congr' ?_
    filter_upwards [hfilt] with δ hδ
    have hd0 : δ ≠ 0 := fun e => by rw [e, mul_zero] at hδ; exact lt_irrefl 0 hδ.1
    have hδπ : |δ| ≤ π := hδ.2.1.trans (by linarith [pi_pos])
    have h2δπ : (1 + 1 : ℝ) * |δ| ≤ π := by linarith [hδ.2.1]
    have hδ3 : |δ| ≤ π / 3 := hδ.2.1.trans (by linarith [pi_pos])
    have hre_s := separated_real_sum (r := 1) le_rfl (by simpa using h2δπ)
    have him_s := adjacent_imag_integral hδ3
    have hden : (∑' n : ℕ, ‖shiftedAmp t 0 δ n‖^2) = |δ| * (π - |δ|) / (32 * t^2) := by
      refine HasSum.tsum_eq ?_
      convert amplitude_power t hδπ using 1
      funext n; rw [shiftedAmp_norm (by linarith : 0 < t + 0), add_zero]
    have hnum : (∑' n : ℕ, star (shiftedAmp t 0 δ n) * shiftedAmp t δ δ n) =
        (((-(δ^2 / 2) / (16 * t * (t + δ)) : ℝ) : ℂ)) +
        (((∫ u in (0 : ℝ)..δ, Real.log (2 * cos u)) / (16 * t * (t + δ)) : ℝ) : ℂ) * I := by
      have hre_s' : HasSum (fun n : ℕ => sin (((n : ℝ) + 1) * δ)^2 *
          cos (2 * ((n : ℝ) + 1) * δ) / ((n : ℝ) + 1)^2) (-(δ^2 / 2)) := by
        simpa using hre_s
      have hs := ((Complex.ofRealCLM.hasSum hre_s').add
        ((Complex.ofRealCLM.hasSum him_s).mul_right I)).mul_left
        (((1 / (16 * t * (t + δ)) : ℝ) : ℂ))
      refine HasSum.tsum_eq ?_
      convert hs using 1
      · funext n
        rw [shiftedAmp_inner ht hδ.2.2 n, exp_ofReal_I]
        simp only [Complex.ofRealCLM_apply]; push_cast; field_simp
      · simp only [Complex.ofRealCLM_apply]; push_cast; ring
    rw [hnum, hden]
    push_cast; ring
  constructor
  · have hpos := hcommon 1 (𝓝[>] 0) (Or.inl rfl) ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    · simpa using hpos
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < min (π / 4) (t / 2)))]
        with δ hgt hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
      have h1 : |δ| ≤ π / 4 := hball.le.trans (min_le_left _ _)
      have h2 : |δ| ≤ t / 2 := hball.le.trans (min_le_right _ _)
      exact ⟨by linarith [Set.mem_Ioi.mp hgt], h1, by linarith [(abs_le.mp h2).1]⟩
  · have hneg := hcommon (-1) (𝓝[<] 0) (Or.inr rfl) ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    · simpa using hneg
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < min (π / 4) (t / 2)))]
        with δ hlt hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
      have h1 : |δ| ≤ π / 4 := hball.le.trans (min_le_left _ _)
      have h2 : |δ| ≤ t / 2 := hball.le.trans (min_le_right _ _)
      exact ⟨by linarith [Set.mem_Iio.mp hlt], h1, by linarith [(abs_le.mp h2).1]⟩

/-- **Topological `π`-echo limit:** at any integer half-period `τ = m π` with
`t + m π > 0`, the cross-correlation ratio converges to `t / (t + m π)`,
independent of `δ` and gain! -/
theorem echo_limit {t : ℝ} (m : ℤ) (ht : 0 < t) (htm : 0 < t + (m : ℝ) * π) :
    Tendsto (fun δ : ℝ =>
        (∑' n : ℕ, star (shiftedAmp t 0 δ n) * shiftedAmp t ((m : ℝ) * π) δ n) /
          ((∑' n : ℕ, ‖shiftedAmp t 0 δ n‖^2 : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 (((t / (t + (m : ℝ) * π) : ℝ) : ℂ))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) pi_pos)] with δ hd0 hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
  have hden : (∑' n : ℕ, ‖shiftedAmp t 0 δ n‖^2) = |δ| * (π - |δ|) / (32 * t^2) := by
    have ha := amplitude_power t hball.le
    refine HasSum.tsum_eq ?_
    convert ha using 1
    funext n; rw [shiftedAmp_norm (by linarith : 0 < t + 0), add_zero]
  have hnum : (∑' n : ℕ, star (shiftedAmp t 0 δ n) * shiftedAmp t ((m : ℝ) * π) δ n) =
      ((|δ| * (π - |δ|) / (32 * t * (t + (m : ℝ) * π)) : ℝ) : ℂ) := by
    have hfold := (folded hball.le).mul_left (1 / (16 * t * (t + (m : ℝ) * π)))
    have hsum_c : HasSum (fun n : ℕ => ((1 / (16 * t * (t + (m : ℝ) * π)) *
        (sin (((n : ℝ) + 1) * δ)^2 / ((n : ℝ) + 1)^2) : ℝ) : ℂ))
        ((1 / (16 * t * (t + (m : ℝ) * π)) * (|δ| * (π - |δ|) / 2) : ℝ) : ℂ) :=
      Complex.ofRealCLM.hasSum hfold
    refine HasSum.tsum_eq ?_
    convert hsum_c using 1
    · funext n
      rw [shiftedAmp_inner ht htm n, echo_phase m n, mul_one]
      congr 1; field_simp
    · congr 1; field_simp; ring
  rw [hnum, hden, ← Complex.ofReal_div]
  congr 1
  have habs : |δ| ≠ 0 := abs_ne_zero.mpr hd0
  have hpi : π - |δ| ≠ 0 := by linarith
  field_simp [habs, hpi, ht.ne', htm.ne']

/-- **Gain-free, spectrometer-free area recovery from the first topological echo:**
from `ρ₁ = t / (t + π)`, `π * ρ₁ / (1 - ρ₁) = t` identically! -/
theorem echo_area_recovery {t : ℝ} (ht : 0 < t) :
    let ρ := t / (t + π)
    π * ρ / (1 - ρ) = t ∧ ρ < 1 := by
  intro ρ
  have hp : 0 < t + π := by linarith [pi_pos]
  constructor
  · dsimp only [ρ]
    have h1 : 1 - t / (t + π) = π / (t + π) := by field_simp; ring
    rw [h1]
    field_simp [pi_pos.ne', hp.ne']
  · dsimp only [ρ]
    rw [div_lt_one hp]; linarith [pi_pos]

/-- **General `m`-th topological echo area recovery:** for any nonzero echo
index `m : ℤ` (`m ≠ 0`) with `t + m * π > 0`, from `ρ_m = t / (t + m * π)`,
`m * π * ρ_m / (1 - ρ_m) = t` identically (whereas applying the `m = 1`
formula to the `m`-th echo returns `t / m`). -/
theorem echo_area_recovery_m {t : ℝ} {m : ℤ} (hm : m ≠ 0)
    (htm : 0 < t + (m : ℝ) * π) :
    let ρ := t / (t + (m : ℝ) * π)
    (m : ℝ) * π * ρ / (1 - ρ) = t ∧ π * ρ / (1 - ρ) = t / (m : ℝ) := by
  intro ρ
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have h1 : 1 - t / (t + (m : ℝ) * π) = (m : ℝ) * π / (t + (m : ℝ) * π) := by
    field_simp [htm.ne']; ring
  constructor
  · dsimp only [ρ]; rw [h1]; field_simp [hmR, pi_pos.ne', htm.ne']
  · dsimp only [ρ]; rw [h1]
    have htm' : t + π * (m : ℝ) ≠ 0 := by linarith
    field_simp [hmR, pi_pos.ne', htm.ne', htm']

/-- **Direction of area change from the sign of `1 - ρ_{±1}`:**
forward echo (`+π`) satisfies `ρ < 1`, whereas backward echo (`-π`, for `t > π`)
satisfies `ρ > 1`. -/
theorem echo_direction {t : ℝ} (ht : π < t) :
    t / (t + π) < 1 ∧ 1 < t / (t - π) := by
  have hp : 0 < t + π := by linarith [pi_pos]
  have hm : 0 < t - π := by linarith
  exact ⟨(div_lt_one hp).mpr (by linarith [pi_pos]), (one_lt_div hm).mpr (by linarith [pi_pos])⟩

/-- **Non-echo vanishing:** for every shift `τ ∈ (0, π)`, the short-interval
cross-correlation ratio tends to `0` as `δ → 0`. -/
theorem nonecho_limit {t τ : ℝ} (ht : 0 < t) (hτ0 : 0 < τ) (hτπ : τ < π) :
    Tendsto (fun δ : ℝ =>
        (∑' n : ℕ, star (shiftedAmp t 0 δ n) * shiftedAmp t τ δ n) /
          ((∑' n : ℕ, ‖shiftedAmp t 0 δ n‖^2 : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 0) := by
  have htτ : 0 < t + τ := by linarith
  set ε₀ := min (τ / 2) ((π - τ) / 2)
  have hε₀ : 0 < ε₀ := lt_min (half_pos hτ0) (half_pos (by linarith))
  set c := min (sin (τ - ε₀)) (sin (τ + ε₀))
  have hc : 0 < c := by
    refine lt_min (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · linarith [min_le_left (τ / 2) ((π - τ) / 2)]
    · linarith [min_le_left (τ / 2) ((π - τ) / 2)]
    · linarith [min_le_right (τ / 2) ((π - τ) / 2)]
    · linarith [min_le_right (τ / 2) ((π - τ) / 2)]
  -- Bound the norm by `O(|δ|)` on `0 < |δ| < ε₀`.
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdom : Tendsto (fun δ : ℝ =>
      (32 * t^2 * (1 / 2 + 4 / c) * |δ|) / (16 * t * (t + τ) * (π - |δ|))) (𝓝[≠] 0) (𝓝 0) := by
    have hz : Tendsto (fun δ : ℝ => |δ|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((tendsto_id : Tendsto (fun δ : ℝ => δ) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds).abs
    have h1 := hz.const_mul (32 * t^2 * (1 / 2 + 4 / c))
    have h2 := (tendsto_const_nhds (x := π) |>.sub hz).const_mul (16 * t * (t + τ))
    have hd : 16 * t * (t + τ) * (π - 0) ≠ 0 := by
      simp only [sub_zero]; exact mul_ne_zero (by positivity) pi_pos.ne'
    simpa using h1.div h2 hd
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hε₀)] with δ hd0 hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
  have hδ1 : |δ| ≤ τ := hball.le.trans ((min_le_left _ _).trans (by linarith))
  have hδ2 : τ + |δ| ≤ π := by linarith [hball.le.trans (min_le_right _ _)]
  have hδπ : |δ| ≤ π := by linarith
  have hsin : ∀ x ∈ Icc (τ - |δ|) (τ + |δ|), c ≤ sin x := by
    intro x hx
    have hx_lo : τ - ε₀ ≤ x := by linarith [hx.1, hball.le]
    have hx_hi : x ≤ τ + ε₀ := by linarith [hx.2, hball.le]
    have h_lo_pos : 0 < τ - ε₀ := by linarith [min_le_left (τ / 2) ((π - τ) / 2)]
    have h_hi_lt : τ + ε₀ < π := by linarith [min_le_right (τ / 2) ((π - τ) / 2)]
    rcases le_total x (π / 2) with hle | hge
    · exact (min_le_left _ _).trans (Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith) hle hx_lo)
    · have h1 : sin (τ + ε₀) ≤ sin x := by
        rw [← Real.sin_pi_sub (τ + ε₀), ← Real.sin_pi_sub x]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      exact (min_le_right _ _).trans h1
  have hden : (∑' n : ℕ, ‖shiftedAmp t 0 δ n‖^2) = |δ| * (π - |δ|) / (32 * t^2) := by
    refine HasSum.tsum_eq ?_
    convert amplitude_power t hδπ using 1
    funext n; rw [shiftedAmp_norm (by linarith : 0 < t + 0), add_zero]
  have hre_s := disjoint_real_sum hδ1 hδ2
  have him_b := nonecho_imag_bound hc hsin
  have hsum_re : Summable (fun n : ℕ => sin (((n : ℝ) + 1) * δ)^2 *
      cos (2 * ((n : ℝ) + 1) * τ) / ((n : ℝ) + 1)^2) := hre_s.summable
  have hsum_im : Summable (fun n : ℕ => sin (((n : ℝ) + 1) * δ)^2 *
      sin (2 * ((n : ℝ) + 1) * τ) / ((n : ℝ) + 1)^2) :=
    summable_div_sq (C := 1) (fun n => by
      rw [abs_mul, abs_pow]
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _))
        (abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hnum_split : (∑' n : ℕ, star (shiftedAmp t 0 δ n) * shiftedAmp t τ δ n) =
      (((1 / (16 * t * (t + τ)) : ℝ) : ℂ)) *
        (((∑' n : ℕ, sin (((n : ℝ) + 1) * δ)^2 * cos (2 * ((n : ℝ) + 1) * τ) / ((n : ℝ) + 1)^2 : ℝ) : ℂ) +
         ((∑' n : ℕ, sin (((n : ℝ) + 1) * δ)^2 * sin (2 * ((n : ℝ) + 1) * τ) / ((n : ℝ) + 1)^2 : ℝ) : ℂ) * I) := by
    have hs := ((Complex.ofRealCLM.hasSum hsum_re.hasSum).add
      ((Complex.ofRealCLM.hasSum hsum_im.hasSum).mul_right I)).mul_left
      (((1 / (16 * t * (t + τ)) : ℝ) : ℂ))
    refine HasSum.tsum_eq ?_
    convert hs using 1
    funext n
    rw [shiftedAmp_inner ht htτ n, exp_ofReal_I]
    simp only [Complex.ofRealCLM_apply]; push_cast; field_simp
  rw [norm_div, hnum_split, hden, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by
      have : 0 < |δ| := abs_pos.mpr hd0
      have : 0 < π - |δ| := by linarith [hball.le.trans (min_le_right _ _)]
      positivity)]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hnorm_ci : ‖(((∑' n : ℕ, sin (((n : ℝ) + 1) * δ)^2 * cos (2 * ((n : ℝ) + 1) * τ) / ((n : ℝ) + 1)^2 : ℝ) : ℂ) +
      ((∑' n : ℕ, sin (((n : ℝ) + 1) * δ)^2 * sin (2 * ((n : ℝ) + 1) * τ) / ((n : ℝ) + 1)^2 : ℝ) : ℂ) * I)‖ ≤
      (1 / 2 + 4 / c) * δ^2 := by
    rw [hre_s.tsum_eq]
    have htri := norm_add_le
      ((-(δ^2 / 2) : ℝ) : ℂ)
      (((∑' n : ℕ, sin (((n : ℝ) + 1) * δ)^2 * sin (2 * ((n : ℝ) + 1) * τ) / ((n : ℝ) + 1)^2 : ℝ) : ℂ) * I)
    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)] at htri
    linarith
  have habs : 0 < |δ| := abs_pos.mpr hd0
  have hpi : 0 < π - |δ| := by linarith [hball.le.trans (min_le_right _ _)]
  calc _ ≤ (1 / (16 * t * (t + τ)) * ((1 / 2 + 4 / c) * δ^2)) / (|δ| * (π - |δ|) / (32 * t^2)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_ci (by positivity)) (by positivity)
    _ = (32 * t^2 * (1 / 2 + 4 / c) * |δ|) / (16 * t * (t + τ) * (π - |δ|)) := by
        rw [← sq_abs δ]
        field_simp [habs.ne', hpi.ne', ht.ne', htτ.ne']

/-- **Non-echo vanishing for EVERY `τ ∉ πℤ` (periodic extension of `nonecho_limit`):**
for any real shift `τ` with `0 < t + τ` and `∀ m : ℤ, τ ≠ m * π`, reducing
`τ' = τ - ⌊τ / π⌋ * π ∈ (0, π)` leaves the phase factor `exp(2 i k τ)`
unchanged (`echo_phase`), so the short-interval cross-correlation ratio tends
to `0` as `δ → 0`. -/
theorem nonecho_limit_all {t τ : ℝ} (ht : 0 < t) (htτ : 0 < t + τ)
    (hnot : ∀ m : ℤ, τ ≠ (m : ℝ) * π) :
    Tendsto (fun δ : ℝ =>
        (∑' n : ℕ, star (shiftedAmp t 0 δ n) * shiftedAmp t τ δ n) /
          ((∑' n : ℕ, ‖shiftedAmp t 0 δ n‖^2 : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 0) := by
  set m : ℤ := ⌊τ / π⌋
  set τ' : ℝ := τ - (m : ℝ) * π
  have hτ'0 : 0 < τ' := by
    have hle : (m : ℝ) ≤ τ / π := Int.floor_le (τ / π)
    have hge : (m : ℝ) * π ≤ τ := (le_div_iff₀ pi_pos).mp hle
    have hne : τ ≠ (m : ℝ) * π := hnot m
    dsimp only [τ']
    exact lt_of_le_of_ne (sub_nonneg.mpr hge) (sub_ne_zero.mpr hne).symm
  have hτ'π : τ' < π := by
    have hlt : τ / π < (m : ℝ) + 1 := Int.lt_floor_add_one (τ / π)
    have h1 : τ < ((m : ℝ) + 1) * π := (div_lt_iff₀ pi_pos).mp hlt
    dsimp only [τ']; linarith
  have htτ' : 0 < t + τ' := by linarith
  have hbase := (nonecho_limit ht hτ'0 hτ'π).const_mul ((((t + τ') / (t + τ) : ℝ) : ℂ))
  rw [mul_zero] at hbase
  refine hbase.congr' ?_
  filter_upwards with δ
  have hterm : ∀ n : ℕ, star (shiftedAmp t 0 δ n) * shiftedAmp t τ δ n =
      ((((t + τ') / (t + τ) : ℝ) : ℂ)) * (star (shiftedAmp t 0 δ n) * shiftedAmp t τ' δ n) := by
    intro n
    rw [shiftedAmp_inner ht htτ n, shiftedAmp_inner ht htτ' n]
    have hexp : Complex.exp (((2 * ((n : ℝ) + 1) * τ : ℝ) : ℂ) * I) =
        Complex.exp (((2 * ((n : ℝ) + 1) * τ' : ℝ) : ℂ) * I) := by
      have hsplit : (((2 * ((n : ℝ) + 1) * τ : ℝ) : ℂ) * I) =
          (((2 * ((n : ℝ) + 1) * τ' : ℝ) : ℂ) * I) +
          (((2 * ((n : ℝ) + 1) * ((m : ℝ) * π) : ℝ) : ℂ) * I) := by
        dsimp only [τ']; push_cast; ring
      rw [hsplit, Complex.exp_add, echo_phase m n, mul_one]
    rw [hexp, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    field_simp [htτ.ne', htτ'.ne']
  simp_rw [hterm]
  rw [tsum_mul_left, mul_div_assoc]

/-- **Perturbation stability of short-interval correlation ratios:**
any pair-amplitude sequences `x δ, y δ` matching the frozen amplitudes
`shiftedAmp t 0 δ` and `shiftedAmp t (τ δ) δ` within the `GowdyFrozen` envelope
`cap C δ n = C |δ| / (n + 1)` share the exact same correlation-ratio limit `L`
(lifting `adjacent_arrow_limit`, `echo_limit`, and `nonecho_limit` directly to
perturbed / exact-Bessel sequences). -/
theorem perturbed_ratio_limit {t c_t C₁ C₂ : ℝ} {L : ℂ} {f : Filter ℝ}
    {x y : ℝ → ℕ → ℂ} {τ : ℝ → ℝ} {I : ℝ → ℂ} {X : ℝ → ℝ}
    (ht : 0 < t) (hct : 0 < c_t) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hzero : Tendsto (fun δ : ℝ => δ) f (𝓝 0))
    (hne0 : ∀ᶠ δ in f, δ ≠ 0)
    (hτ_lb : ∀ᶠ δ in f, c_t ≤ t + τ δ)
    (hI : ∀ᶠ δ in f, HasSum (fun n => star (x δ n) * y δ n) (I δ))
    (hX : ∀ᶠ δ in f, HasSum (fun n => ‖x δ n‖^2) (X δ))
    (hdx : ∀ᶠ δ in f, ∀ n, ‖x δ n - shiftedAmp t 0 δ n‖ ≤ cap C₁ δ n)
    (hdy : ∀ᶠ δ in f, ∀ n, ‖y δ n - shiftedAmp t (τ δ) δ n‖ ≤ cap C₂ δ n)
    (href : Tendsto (fun δ =>
        (∑' n : ℕ, star (shiftedAmp t 0 δ n) * shiftedAmp t (τ δ) δ n) /
          ((∑' n : ℕ, ‖shiftedAmp t 0 δ n‖^2 : ℝ) : ℂ)) f (𝓝 L)) :
    Tendsto (fun δ => I δ / ((X δ : ℝ) : ℂ)) f (𝓝 L) := by
  have hpi : ∀ᶠ δ in f, |δ| < π := by
    have := (Metric.tendsto_nhds.mp hzero) π pi_pos
    exact this.mono fun δ h => by simpa [Real.dist_eq] using h
  -- 1. Denominator `X δ / |δ| → density t > 0`.
  have hX_lim : Tendsto (fun δ => X δ / |δ|) f (𝓝 (density t)) := by
    have henv : Tendsto (fun δ => envelope t C₁ |δ|) f (𝓝 0) := by
      have h := ((envelope_continuous t C₁).continuousAt (x := 0)).tendsto.comp
        (by simpa using hzero.abs)
      simpa [Function.comp_def, envelope_zero] using h
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ henv
    filter_upwards [hne0, hpi, hX, hdx] with δ hd0 hδπ hXδ hdxδ
    rw [Real.dist_eq]
    refine window hXδ hd0 hδπ.le (fun n => ?_)
    have hnorm_eq : ‖shiftedAmp t 0 δ n‖ = amplitude t δ n := by
      simpa using shiftedAmp_norm (t := t) (τ := 0) (δ := δ) (by linarith) n
    rw [← hnorm_eq]
    exact (abs_norm_sub_norm_le (x δ n) (shiftedAmp t 0 δ n)).trans (hdxδ n)
  -- 2. Reference denominator `U δ / |δ| → density t`.
  have hU_lim : Tendsto (fun δ => (∑' n : ℕ, ‖shiftedAmp t 0 δ n‖^2) / |δ|) f (𝓝 (density t)) := by
    have hlin : Tendsto (fun δ : ℝ => (π - |δ|) / (32 * t^2)) f (𝓝 (density t)) := by
      have := (tendsto_const_nhds (x := π) |>.sub hzero.abs).div_const (32 * t^2)
      simpa [density] using this
    refine hlin.congr' ?_
    filter_upwards [hne0, hpi] with δ hd0 hδπ
    have hU : (∑' n : ℕ, ‖shiftedAmp t 0 δ n‖^2) = |δ| * (π - |δ|) / (32 * t^2) := by
      refine HasSum.tsum_eq ?_
      convert amplitude_power t hδπ.le using 1
      funext n; rw [shiftedAmp_norm (by linarith : 0 < t + 0), add_zero]
    rw [hU]
    have habs : |δ| ≠ 0 := abs_ne_zero.mpr hd0
    field_simp [habs]
  -- 3. Numerator perturbation `(I δ - J δ) / |δ| → 0`.
  set K₁ : ℝ := (√(π / (32 * t^2)) * C₂ + √(π / (32 * c_t^2)) * C₁) * √(π^2 / 6)
  set K₂ : ℝ := C₁ * C₂ * (π^2 / 6)
  have hdiff_lim : Tendsto (fun δ =>
      (I δ - ∑' n : ℕ, star (shiftedAmp t 0 δ n) * shiftedAmp t (τ δ) δ n) / ((|δ| : ℝ) : ℂ))
      f (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun δ : ℝ => K₁ * √|δ| + K₂ * |δ|) f (𝓝 0) := by
      have h1 := (Real.continuous_sqrt.continuousAt.tendsto.comp hzero.abs).const_mul K₁
      have h2 := hzero.abs.const_mul K₂
      simpa [Function.comp_def] using h1.add h2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
    filter_upwards [hne0, hpi, hτ_lb, hI, hdx, hdy] with δ hd0 hδπ hτδ hIδ hdxδ hdyδ
    have habs : 0 < |δ| := abs_pos.mpr hd0
    have htτ : 0 < t + τ δ := hct.trans_le hτδ
    have hU : HasSum (fun n => ‖shiftedAmp t 0 δ n‖^2) (|δ| * (π - |δ|) / (32 * t^2)) := by
      convert amplitude_power t hδπ.le using 1
      funext n; rw [shiftedAmp_norm (by linarith : 0 < t + 0), add_zero]
    have hV : HasSum (fun n => ‖shiftedAmp t (τ δ) δ n‖^2) (|δ| * (π - |δ|) / (32 * (t + τ δ)^2)) := by
      convert amplitude_power (t + τ δ) hδπ.le using 1
      funext n; rw [shiftedAmp_norm htτ]
    have hJ : Summable (fun n => star (shiftedAmp t 0 δ n) * shiftedAmp t (τ δ) δ n) := by
      apply Summable.of_norm_bounded (inverse_power.summable.mul_left (1 / (16 * t * (t + τ δ))))
      intro n
      rw [shiftedAmp_inner ht htτ n, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
        mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsin : sin (((n : ℝ) + 1) * δ)^2 ≤ 1 := Real.sin_sq_le_one _
      have h1 : sin (((n : ℝ) + 1) * δ)^2 / (16 * ((n : ℝ) + 1)^2 * t * (t + τ δ)) ≤
          1 / (16 * ((n : ℝ) + 1)^2 * t * (t + τ δ)) :=
        div_le_div_of_nonneg_right hsin (by positivity)
      exact h1.trans_eq (by field_simp)
    have hic := inner_comparison hIδ hJ.hasSum hU hV (cap_sum C₁ δ) (cap_sum C₂ δ) hdxδ hdyδ
    have hU_le : |δ| * (π - |δ|) / (32 * t^2) ≤ (π / (32 * t^2)) * |δ| := by
      have h1 : π - |δ| ≤ π := by linarith
      calc |δ| * (π - |δ|) / (32 * t^2) ≤ |δ| * π / (32 * t^2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 habs.le) (by positivity)
        _ = (π / (32 * t^2)) * |δ| := by ring
    have hV_le : |δ| * (π - |δ|) / (32 * (t + τ δ)^2) ≤ (π / (32 * c_t^2)) * |δ| := by
      have h1 : π - |δ| ≤ π := by linarith
      have h2 : c_t^2 ≤ (t + τ δ)^2 := pow_le_pow_left₀ hct.le hτδ 2
      calc |δ| * (π - |δ|) / (32 * (t + τ δ)^2)
          ≤ |δ| * π / (32 * c_t^2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1 habs.le)
              (by positivity) (by nlinarith)
        _ = (π / (32 * c_t^2)) * |δ| := by ring
    have hsU : √(|δ| * (π - |δ|) / (32 * t^2)) ≤ √(π / (32 * t^2)) * √|δ| := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hU_le
    have hsV : √(|δ| * (π - |δ|) / (32 * (t + τ δ)^2)) ≤ √(π / (32 * c_t^2)) * √|δ| := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hV_le
    have hsE1 : √(C₁^2 * |δ|^2 * (π^2 / 6)) = C₁ * |δ| * √(π^2 / 6) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hC₁, Real.sqrt_sq habs.le]
    have hsE2 : √(C₂^2 * |δ|^2 * (π^2 / 6)) = C₂ * |δ| * √(π^2 / 6) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hC₂, Real.sqrt_sq habs.le]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_abs]
    have hnum_le : ‖I δ - ∑' n : ℕ, star (shiftedAmp t 0 δ n) * shiftedAmp t (τ δ) δ n‖ ≤
        (K₁ * √|δ| + K₂ * |δ|) * |δ| := by
      rw [hsE1, hsE2] at hic
      have hp1 : √(|δ| * (π - |δ|) / (32 * t^2)) * (C₂ * |δ| * √(π^2 / 6)) ≤
          (√(π / (32 * t^2)) * √|δ|) * (C₂ * |δ| * √(π^2 / 6)) :=
        mul_le_mul_of_nonneg_right hsU (by positivity)
      have hp2 : √(|δ| * (π - |δ|) / (32 * (t + τ δ)^2)) * (C₁ * |δ| * √(π^2 / 6)) ≤
          (√(π / (32 * c_t^2)) * √|δ|) * (C₁ * |δ| * √(π^2 / 6)) :=
        mul_le_mul_of_nonneg_right hsV (by positivity)
      have hsq : √(π^2 / 6) * √(π^2 / 6) = π^2 / 6 := Real.mul_self_sqrt (by positivity)
      have hprod_eq : (C₁ * |δ| * √(π^2 / 6)) * (C₂ * |δ| * √(π^2 / 6)) = K₂ * |δ| * |δ| := by
        dsimp only [K₂]
        calc (C₁ * |δ| * √(π^2 / 6)) * (C₂ * |δ| * √(π^2 / 6))
            = C₁ * C₂ * (√(π^2 / 6) * √(π^2 / 6)) * |δ| * |δ| := by ring
          _ = C₁ * C₂ * (π^2 / 6) * |δ| * |δ| := by rw [hsq]
      dsimp only [K₁]
      linarith
    exact (div_le_iff₀ habs).mpr hnum_le
  -- 4. Combine `I δ / |δ| = J δ / |δ| + (I δ - J δ) / |δ| → L * density t` and divide by `X δ / |δ| → density t`.
  have hJ_lim : Tendsto (fun δ =>
      (∑' n : ℕ, star (shiftedAmp t 0 δ n) * shiftedAmp t (τ δ) δ n) / ((|δ| : ℝ) : ℂ))
      f (𝓝 (L * ((density t : ℝ) : ℂ))) := by
    have hprod := href.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hU_lim)
    refine hprod.congr' ?_
    filter_upwards [hne0, hpi] with δ hd0 hδπ
    have hU : (∑' n : ℕ, ‖shiftedAmp t 0 δ n‖^2) = |δ| * (π - |δ|) / (32 * t^2) := by
      refine HasSum.tsum_eq ?_
      convert amplitude_power t hδπ.le using 1
      funext n; rw [shiftedAmp_norm (by linarith : 0 < t + 0), add_zero]
    have hUpos : 0 < ∑' n : ℕ, ‖shiftedAmp t 0 δ n‖^2 := by
      rw [hU]
      have h1 : 0 < |δ| := abs_pos.mpr hd0
      have h2 : 0 < π - |δ| := by linarith
      positivity
    have hUne : ((∑' n : ℕ, ‖shiftedAmp t 0 δ n‖^2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hUpos.ne'
    simp only [Function.comp_def, Complex.ofReal_div]
    field_simp [hUne]
  have hI_lim : Tendsto (fun δ => I δ / ((|δ| : ℝ) : ℂ)) f (𝓝 (L * ((density t : ℝ) : ℂ))) := by
    have hadd := hJ_lim.add hdiff_lim
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [hne0] with δ hd0
    have habs : ((|δ| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hd0)
    field_simp [habs]; ring
  have hd_ne : ((density t : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by unfold density; positivity)
  have hquot := hI_lim.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hX_lim) hd_ne
  rw [mul_div_cancel_right₀ L hd_ne] at hquot
  refine hquot.congr' ?_
  filter_upwards [hne0] with δ hd0
  have habs : ((|δ| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hd0)
  simp only [Pi.div_apply, Function.comp_def, Complex.ofReal_div]
  rw [div_div_div_cancel_right₀ habs]

/-- **Common per-mode phase invariance for perturbed correlation ratios:**
exact Gowdy pair amplitudes carry the mode-dependent unit base phase
`c n = e^{2 i (n + 1) (t - s)}` (`‖c n‖ = 1`) dropped by `shiftedAmp`. Because
`star (c n * a) * (c n * b) = star a * b`, any perturbed sequences `x δ, y δ`
matching `c n * shiftedAmp t 0 δ n` and `c n * shiftedAmp t (τ δ) δ n` within
the `GowdyFrozen` envelope `cap C δ n` share the exact same correlation-ratio
limit `L`. -/
theorem perturbed_ratio_limit_phased {t c_t C₁ C₂ : ℝ} {L : ℂ} {f : Filter ℝ}
    {c : ℕ → ℂ} {x y : ℝ → ℕ → ℂ} {τ : ℝ → ℝ} {I : ℝ → ℂ} {X : ℝ → ℝ}
    (hc : ∀ n, ‖c n‖ = 1)
    (ht : 0 < t) (hct : 0 < c_t) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hzero : Tendsto (fun δ : ℝ => δ) f (𝓝 0))
    (hne0 : ∀ᶠ δ in f, δ ≠ 0)
    (hτ_lb : ∀ᶠ δ in f, c_t ≤ t + τ δ)
    (hI : ∀ᶠ δ in f, HasSum (fun n => star (x δ n) * y δ n) (I δ))
    (hX : ∀ᶠ δ in f, HasSum (fun n => ‖x δ n‖^2) (X δ))
    (hdx : ∀ᶠ δ in f, ∀ n, ‖x δ n - c n * shiftedAmp t 0 δ n‖ ≤ cap C₁ δ n)
    (hdy : ∀ᶠ δ in f, ∀ n, ‖y δ n - c n * shiftedAmp t (τ δ) δ n‖ ≤ cap C₂ δ n)
    (href : Tendsto (fun δ =>
        (∑' n : ℕ, star (shiftedAmp t 0 δ n) * shiftedAmp t (τ δ) δ n) /
          ((∑' n : ℕ, ‖shiftedAmp t 0 δ n‖^2 : ℝ) : ℂ)) f (𝓝 L)) :
    Tendsto (fun δ => I δ / ((X δ : ℝ) : ℂ)) f (𝓝 L) := by
  have hc_mul : ∀ n, star (c n) * c n = 1 := fun n => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc n]
    simp
  have hc_mul' : ∀ n, c n * star (c n) = 1 := fun n => by
    rw [mul_comm, hc_mul n]
  let x' : ℝ → ℕ → ℂ := fun δ n => star (c n) * x δ n
  let y' : ℝ → ℕ → ℂ := fun δ n => star (c n) * y δ n
  refine perturbed_ratio_limit (x := x') (y := y') ht hct hC₁ hC₂ hzero hne0 hτ_lb ?_ ?_ ?_ ?_ href
  · refine hI.mono fun δ hIδ => ?_
    convert hIδ using 1; funext n
    dsimp only [x', y']
    rw [star_mul, star_star]
    calc star (x δ n) * c n * (star (c n) * y δ n)
        = (c n * star (c n)) * (star (x δ n) * y δ n) := by ring
      _ = star (x δ n) * y δ n := by rw [hc_mul' n, one_mul]
  · refine hX.mono fun δ hXδ => ?_
    convert hXδ using 1; funext n
    dsimp only [x']
    rw [norm_mul, norm_star, hc n, one_mul]
  · refine hdx.mono fun δ hdxδ n => ?_
    dsimp only [x']
    have h1 : star (c n) * x δ n - shiftedAmp t 0 δ n =
        star (c n) * (x δ n - c n * shiftedAmp t 0 δ n) := by
      rw [mul_sub, ← mul_assoc, hc_mul n, one_mul]
    rw [h1, norm_mul, norm_star, hc n, one_mul]
    exact hdxδ n
  · refine hdy.mono fun δ hdyδ n => ?_
    dsimp only [y']
    have h1 : star (c n) * y δ n - shiftedAmp t (τ δ) δ n =
        star (c n) * (y δ n - c n * shiftedAmp t (τ δ) δ n) := by
      rw [mul_sub, ← mul_assoc, hc_mul n, one_mul]
    rw [h1, norm_mul, norm_star, hc n, one_mul]
    exact hdyδ n

/-- **Unsigned elapsed interval width recovery:**
comparing the low-mode quadratic variance `W_N ~ N δ² / (16 π² t²)` with the
full-mode linear cusp `V ~ |δ| / (32 π t²)` yields `π W_N / (2 N V) = |δ|`. -/
theorem elapsed_width_identity {t δ : ℝ} {N : ℕ}
    (ht : 0 < t) (hN : 0 < N) (hd : δ ≠ 0) :
    let W := (N : ℝ) * δ^2 / (16 * π^2 * t^2)
    let V := |δ| / (32 * π * t^2)
    π * W / (2 * (N : ℝ) * V) = |δ| := by
  intro W V
  dsimp only [W, V]
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have habs : |δ| ≠ 0 := abs_ne_zero.mpr hd
  rw [← sq_abs δ]
  field_simp [hNp.ne', habs, pi_pos.ne', ht.ne']
  ring

end ModularTime.Gowdy.Metric
