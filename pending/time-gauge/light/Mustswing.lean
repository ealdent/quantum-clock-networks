import Lightpaths

/- **When the mean value of one quantity must change.** `O` is any bounded quantity of matter with finitely many levels. The condition `Unsteady` is about Schrödinger's equation in classical light only: there is no light with a field that is not zero at the beginning, and no first state, for which the mean value of `O` stays the same for all later times. Then the mean value of `O` changes by a fixed amount along the course of the light, in all states of matter and light with a field of a fixed size (`laws_swing`, `found_swing`). The amount and the time do not depend on the strength of single quanta. The proof uses that the lights of a bounded size with a field that is not too small, together with the states of length one, form a compact set. -/
namespace Mustswing
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace
open OneTime (turn)
open Portrait (area)
open Asklight (seen)
open Lightclock (turned)
open Lightforce (field felt quanta mix mix_tame seen_mix)
open Inlight (Evolves)
open Bodycourse (Law)
open Weaklight (Steady)
open Pairsums Lightpaths

section one
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The mean value of the quantity `O` in the state `v`, with the weight `‖v‖ ^ 2`. -/
noncomputable def mean (O : W →L[ℂ] W) (v : W) : ℝ := (⟪v, O v⟫_ℂ).re

theorem mean_small (O : W →L[ℂ] W) (v : W) : |mean O v| ≤ ‖O‖ * ‖v‖ ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have := mul_le_mul_of_nonneg_left (O.le_opNorm v) (norm_nonneg v)
  linarith

theorem mean_smul (O : W →L[ℂ] W) (c : ℂ) (v : W) : mean O (c • v) = ‖c‖ ^ 2 * mean O v := by
  rw [mean, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, mul_comm (starRingEnd ℂ c), Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul, mean]

theorem mean_cont (O : W →L[ℂ] W) : Continuous (mean O) := by
  unfold mean
  fun_prop

/-- Two states that are near each other have mean values that are near each other. -/
theorem mean_near (O : W →L[ℂ] W) (v w : W) : |mean O v - mean O w| ≤ ‖O‖ * ((‖v‖ + ‖w‖) * ‖v - w‖) := by
  have e : ⟪v, O v⟫_ℂ - ⟪w, O w⟫_ℂ = ⟪v, O (v - w)⟫_ℂ + ⟪v - w, O w⟫_ℂ := by
    rw [map_sub, inner_sub_right, inner_sub_left]
    ring
  rw [mean, mean, ← Complex.sub_re, e]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  have a := (norm_inner_le_norm (𝕜 := ℂ) v (O (v - w))).trans (mul_le_mul_of_nonneg_left (O.le_opNorm _) (norm_nonneg v))
  have b := (norm_inner_le_norm (𝕜 := ℂ) (v - w) (O w)).trans (mul_le_mul_of_nonneg_left (O.le_opNorm _) (norm_nonneg (v - w)))
  linarith

end one

variable {κ : Type*} [Fintype κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {h d O : W →L[ℂ] W}

/-- **The mean value of `O` does not stay the same in any light.** The path `q` obeys Schrödinger's equation of matter with the energy `h`, on which the field of a classical light acts through the quantity `d`. The field is not zero at the beginning. Then there is a later time at which the mean value of `O` is not the first one. -/
def Unsteady (f : κ → ℝ) (h d O : W →L[ℂ] W) : Prop := ∀ (a : κ → ℂ) (q : ℝ → W), wave f a 0 ≠ 0 → ‖q 0‖ = 1 → (∀ t, HasDerivAt q (-Complex.I • (h (q t) + wave f a t • d (q t))) t) → ∃ t, 0 ≤ t ∧ mean O (q t) ≠ mean O (q 0)

/-- The change of the mean value of `O` in the light `a`, added up over the times up to `T`. -/
noncomputable def gain (O : W →L[ℂ] W) (N : (κ → ℂ) → ℝ → W ≃ₗᵢ[ℂ] W) (T : ℝ) (p : (κ → ℂ) × W) : ℝ := ∫ t in (0 : ℝ)..T, |mean O (N p.1 t p.2) - mean O p.2|

variable [CompleteSpace W]

section path
variable {N : (κ → ℂ) → ℝ → W ≃ₗᵢ[ℂ] W}

theorem change_cont (cont : ∀ x, Continuous fun t => R t x) (start : ∀ v, R 0 v = v) (hN : ∀ a, Evolves R (N a) fun t => wave f a t • d) : Continuous fun p : ((κ → ℂ) × W) × ℝ => |mean O (N p.1.1 p.2 p.1.2) - mean O p.1.2| :=
  (((mean_cont O).comp (joint cont start hN)).sub ((mean_cont O).comp continuous_fst.snd)).abs

theorem gain_cont (cont : ∀ x, Continuous fun t => R t x) (start : ∀ v, R 0 v = v) (hN : ∀ a, Evolves R (N a) fun t => wave f a t • d) (T : ℝ) : Continuous (gain O N T) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (p : (κ → ℂ) × W) (t : ℝ) => |mean O (N p.1 t p.2) - mean O p.2|) (change_cont cont start hN) 0 T

theorem gain_mono (cont : ∀ x, Continuous fun t => R t x) (start : ∀ v, R 0 v = v) (hN : ∀ a, Evolves R (N a) fun t => wave f a t • d) {S T : ℝ} (S0 : 0 ≤ S) (ST : S ≤ T) (p : (κ → ℂ) × W) : gain O N S p ≤ gain O N T p := by
  have c := (change_cont (O := O) cont start hN).comp (Continuous.prodMk_right p)
  exact intervalIntegral.integral_mono_interval le_rfl S0 ST (Filter.Eventually.of_forall fun _ => abs_nonneg _) (c.intervalIntegrable _ _)

omit [Fintype κ] [CompleteSpace W] in
theorem gain_smul (T : ℝ) (a : κ → ℂ) (c : ℂ) (q : W) : gain O N T (a, c • q) = ‖c‖ ^ 2 * gain O N T (a, q) := by
  rw [gain, gain, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  show |mean O (N a t (c • q)) - mean O (c • q)| = ‖c‖ ^ 2 * |mean O (N a t q) - mean O q|
  rw [map_smul, mean_smul, mean_smul, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]

/-- **One time and one amount for all lights of a middle size.** -/
theorem gain_least [FiniteDimensional ℂ W] (cont : ∀ x, Continuous fun t => R t x) (start : ∀ v, R 0 v = v) (law : Law R h) (hN : ∀ a, Evolves R (N a) fun t => wave f a t • d) (un : Unsteady f h d O) (Λ : ℝ) {μ : ℝ} (μ0 : 0 < μ) :
    ∃ T c : ℝ, 0 < T ∧ 0 < c ∧ ∀ (a : κ → ℂ) (q : W), ‖a‖ ≤ Λ → μ ≤ |wave f a 0| → c * ‖q‖ ^ 2 ≤ gain O N T (a, q) := by
  haveI : ProperSpace W := FiniteDimensional.proper ℂ W
  set P : Set ((κ → ℂ) × W) := (Metric.closedBall 0 Λ ×ˢ Metric.sphere 0 1) ∩ {p | μ ≤ |wave f p.1 0|} with hP
  have cw : Continuous fun p : (κ → ℂ) × W => |wave f p.1 0| := ((wave_both f).comp (continuous_fst.prodMk continuous_const)).abs
  have comp : IsCompact P := ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).inter_right (isClosed_le continuous_const cw)
  have each : ∀ p ∈ P, ∃ n : ℕ, 0 < gain O N n p := fun p hp => by
    have one : ‖N p.1 0 p.2‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp hp.1.2
    have w0 : wave f p.1 0 ≠ 0 := abs_pos.mp (μ0.trans_le hp.2)
    have z : N p.1 0 p.2 = p.2 := by rw [(hN _).start, start]
    obtain ⟨t, t0, ne⟩ := un p.1 (fun t => N p.1 t p.2) w0 one fun t => path law (hN p.1) p.2 t
    simp only [z] at ne
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have c := (change_cont (O := O) cont start hN).comp (Continuous.prodMk_right p)
    exact ⟨n, intervalIntegral.integral_pos (t0.trans_lt hn) c.continuousOn (fun _ _ => abs_nonneg _) ⟨t, ⟨t0, hn.le⟩, abs_pos.mpr (sub_ne_zero.mpr ne)⟩⟩
  obtain ⟨n, hn⟩ := comp.elim_directed_cover (fun n : ℕ => {p | 0 < gain O N n p}) (fun n => isOpen_lt continuous_const (gain_cont cont start hN n)) (fun p hp => Set.mem_iUnion.mpr (each p hp)) (directed_of_isDirected_le fun a b ab p hp => lt_of_lt_of_le hp (gain_mono cont start hN (Nat.cast_nonneg a) (Nat.cast_le.mpr ab) p))
  obtain ⟨c, c0, hc⟩ : ∃ c, 0 < c ∧ ∀ p ∈ P, c ≤ gain O N n p := by
    rcases P.eq_empty_or_nonempty with e | ne
    · exact ⟨1, one_pos, fun p hp => by rw [e] at hp; exact absurd hp (Set.notMem_empty p)⟩
    · obtain ⟨p, hp, least⟩ := comp.exists_isMinOn ne (gain_cont (O := O) cont start hN n).continuousOn
      exact ⟨_, hn hp, least⟩
  refine ⟨n + 1, c, by positivity, c0, fun a q ha hw => ?_⟩
  refine le_trans ?_ (gain_mono cont start hN (Nat.cast_nonneg n) (by linarith) (a, q))
  by_cases q0 : q = 0
  · rw [q0, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact intervalIntegral.integral_nonneg (Nat.cast_nonneg n) fun _ _ => abs_nonneg _
  have n0 : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr q0
  have e : q = ((‖q‖ : ℝ) : ℂ) • ((‖q‖⁻¹ : ℝ) : ℂ) • q := by rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ n0, Complex.ofReal_one, one_smul]
  have k := hc (a, ((‖q‖⁻¹ : ℝ) : ℂ) • q) ⟨⟨mem_closedBall_zero_iff.mpr ha, mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ n0])⟩, hw⟩
  have g : gain O N n (a, q) = ‖q‖ ^ 2 * gain O N n (a, ((‖q‖⁻¹ : ℝ) : ℂ) • q) := by
    conv_lhs => rw [e]
    rw [gain_smul, Complex.norm_real, norm_norm]
  rw [g, mul_comm]
  exact mul_le_mul_of_nonneg_left k (sq_nonneg _)

end path

section light
variable [DecidableEq κ] {Φ : (κ →₀ ℕ) → W}

/-- The mean strength of one wave in the light that is found. -/
theorem wave_mean (tame : Tame Φ) (one : len Φ = 1) (k : κ) : Integrable (fun z => ‖z k‖ ^ 2 * ‖seen Φ z‖ ^ 2) (area κ) ∧ ∫ z, ‖z k‖ ^ 2 * ‖seen Φ z‖ ^ 2 ∂(area κ) = quanta Φ k + 1 := by
  have s : ∀ z : κ → ℂ, felt (Pi.single k 1) z = z k := fun z => by
    rw [felt, Finset.sum_eq_single k (fun j _ h => by rw [Pi.single_eq_of_ne h]; simp) fun h => absurd (Finset.mem_univ k) h, Pi.single_eq_same]
    simp
  have m : mix (Pi.single k 1) Φ = up k Φ := by
    rw [mix, Finset.sum_eq_single k (fun j _ h => by rw [Pi.single_eq_of_ne h]; simp) fun h => absurd (Finset.mem_univ k) h, Pi.single_eq_same]
    simp
  have e : ∀ z, ‖z k‖ ^ 2 * ‖seen Φ z‖ ^ 2 = ‖seen (up k Φ) z‖ ^ 2 := fun z => by
    rw [← m, seen_mix tame, s, norm_smul, mul_pow, RCLike.norm_conj]
  have n := Asklight.seen_norm (tame.up k).sq
  simp only [e]
  refine ⟨n.1.integrable_norm_pow two_ne_zero, ?_⟩
  rw [n.2, ← len_sq, len_up k tame, one, Lightforce.len_quanta, Real.sq_sqrt (Lightforce.quanta_nonneg _ _), one_pow]

theorem square_split {F A Λ μ η : ℝ} {G c : ℝ} (η0 : 0 < η) (Λ0 : 0 < Λ) (c0 : 0 < c) (G0 : 0 ≤ G) (good : A ≤ Λ → μ ≤ |F| → c ≤ G) : F ^ 2 ≤ μ ^ 2 + η * F ^ 4 + 1 / (4 * η * Λ ^ 2) * A ^ 2 + 1 / (4 * η * c) * G := by
  have a : F ^ 2 ≤ η * F ^ 4 + 1 / (4 * η) := by
    have : η * F ^ 4 + 1 / (4 * η) - F ^ 2 = (2 * η * F ^ 2 - 1) ^ 2 / (4 * η) := by field_simp; ring
    have : 0 ≤ (2 * η * F ^ 2 - 1) ^ 2 / (4 * η) := by positivity
    linarith
  have t1 : 0 ≤ 1 / (4 * η * Λ ^ 2) * A ^ 2 := by positivity
  have t2 : 0 ≤ 1 / (4 * η * c) * G := by positivity
  have t3 : 0 ≤ η * F ^ 4 := by positivity
  by_cases h1 : A ≤ Λ
  · by_cases h2 : μ ≤ |F|
    · have g := good h1 h2
      have : 1 / (4 * η) ≤ 1 / (4 * η * c) * G := by
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 4 * η)]
      linarith [sq_nonneg μ]
    · have := sq_le_sq' (by linarith [abs_nonneg F, not_le.mp h2]) (not_le.mp h2).le
      rw [sq_abs] at this
      linarith
  · have : 1 / (4 * η) ≤ 1 / (4 * η * Λ ^ 2) * A ^ 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      have := pow_le_pow_left₀ Λ0.le (not_le.mp h1).le 2
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 4 * η)]
    linarith [sq_nonneg μ]

theorem weight_split {F A Λ μ η : ℝ} {G c w : ℝ} (η0 : 0 < η) (Λ0 : 0 < Λ) (c0 : 0 < c) (G0 : 0 ≤ G) (w0 : 0 ≤ w) (good : A ≤ Λ → μ ≤ |F| → c * w ≤ G) : F ^ 2 * w ≤ μ ^ 2 * w + η * (F ^ 4 * w) + 1 / (4 * η * Λ ^ 2) * (A ^ 2 * w) + 1 / (4 * η * c) * G := by
  rcases w0.eq_or_lt with e | p
  · rw [← e]
    have : 0 ≤ 1 / (4 * η * c) * G := by positivity
    linarith
  · have k := mul_le_mul_of_nonneg_right (square_split (G := G / w) η0 Λ0 c0 (by positivity) fun a b => (le_div_iff₀ p).mpr (good a b)) p.le
    have e : 1 / (4 * η * c) * (G / w) * w = 1 / (4 * η * c) * G := by field_simp
    linarith

omit [DecidableEq κ] in
/-- The light is not larger than the sum over its waves. -/
theorem size_sum (a : κ → ℂ) : ‖a‖ ^ 2 ≤ ∑ k, ‖a k‖ ^ 2 := by
  have : ‖a‖ ≤ √(∑ k, ‖a k‖ ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun k => Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun k => ‖a k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
  exact (pow_le_pow_left₀ (norm_nonneg _) this 2).trans_eq (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The change of the mean value can be added up over the lights and over the times. -/
theorem change_adds {N : (κ → ℂ) → ℝ → W ≃ₗᵢ[ℂ] W} (cont : ∀ x, Continuous fun t => R t x) (start : ∀ v, R 0 v = v) (hN : ∀ a, Evolves R (N a) fun t => wave f a t • d) (adds : Summable fun n => ‖Φ n‖ ^ 2) (r : κ → ℝ) {T : ℝ} (T0 : 0 ≤ T) :
    Integrable (fun z => gain O N T (fun k => r k * z k, seen Φ z)) (area κ) ∧ ∫ z, gain O N T (fun k => r k * z k, seen Φ z) ∂(area κ) = ∫ t in (0 : ℝ)..T, ∫ z, |mean O (N (fun k => r k * z k) t (seen Φ z)) - mean O (seen Φ z)| ∂(area κ) := by
  haveI : SFinite (area κ) := by unfold area; infer_instance
  haveI : IsFiniteMeasure (volume.restrict (Set.uIoc 0 T)) := ⟨by rw [Measure.restrict_apply_univ, Set.uIoc_of_le T0]; exact measure_Ioc_lt_top⟩
  have mx := Reallight.seen_meas adds
  have ca : Continuous fun z : κ → ℂ => fun k => (r k : ℂ) * z k := by fun_prop
  have mp : StronglyMeasurable fun p : ℝ × (κ → ℂ) => (((fun k => (r k : ℂ) * p.2 k), seen Φ p.2), p.1) :=
    ((ca.comp continuous_snd).stronglyMeasurable.prodMk (mx.comp_measurable measurable_snd)).prodMk continuous_fst.stronglyMeasurable
  have mD := (change_cont (O := O) cont start hN).comp_stronglyMeasurable mp
  have sq : Integrable (fun z => ‖seen Φ z‖ ^ 2) (area κ) := (Asklight.seen_norm adds).1.integrable_norm_pow two_ne_zero
  have int : Integrable (Function.uncurry fun (t : ℝ) (z : κ → ℂ) => |mean O (N (fun k => r k * z k) t (seen Φ z)) - mean O (seen Φ z)|) ((volume.restrict (Set.uIoc 0 T)).prod (area κ)) :=
    ((sq.const_mul (2 * ‖O‖)).comp_snd _).mono' mD.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]
      show |(|mean O (N _ p.1 (seen Φ p.2)) - mean O (seen Φ p.2)|)| ≤ 2 * ‖O‖ * ‖seen Φ p.2‖ ^ 2
      rw [abs_abs]
      have a := mean_small O (N (fun k => r k * p.2 k) p.1 (seen Φ p.2))
      rw [LinearIsometryEquiv.norm_map] at a
      have b := mean_small O (seen Φ p.2)
      have c := abs_sub (mean O (N (fun k => r k * p.2 k) p.1 (seen Φ p.2))) (mean O (seen Φ p.2))
      linarith)
  refine ⟨int.integral_prod_right.congr (Filter.Eventually.of_forall fun z => ?_), (intervalIntegral_integral_swap int).symm⟩
  show ∫ t in Set.uIoc 0 T, _ = gain O N T _
  rw [gain, intervalIntegral.integral_of_le T0, Set.uIoc_of_le T0]
  rfl

/-- **The laws of the matter in the light change the mean value of `O`.** The matter has finitely many levels, the energy `h` and the law `R` that belongs to it. The field acts on the quantity `d`. The quantity `O` is `Unsteady`. Then there are a time `T` and an amount `y`, so that for every strength `l` of single quanta and every state `Φ` of matter and light with the bounds of `Steady`: at some time up to `T` the laws `V z` have changed the mean value of `O` by more than `y`, on the average over all lights `z` that can be found. -/
theorem laws_swing [FiniteDimensional ℂ W] (cont : ∀ x, Continuous fun t => R t x) (start : ∀ v, R 0 v = v) (law : Law R h) (sym : adjoint d = d) (un : Unsteady f h d O) (ρ : κ → ℝ) {N m M : ℝ} (N0 : 0 < N) (m0 : 0 < m) (M0 : 0 < M) :
    ∃ y T : ℝ, 0 < y ∧ 0 < T ∧ ∀ (l : ℝ) (Φ : (κ →₀ ℕ) → W), Steady (fun k => l * ρ k) l N m M Φ → ∀ V : (κ → ℂ) → ℝ → W ≃ₗᵢ[ℂ] W, (∀ z, Evolves R (V z) fun t => field (fun k => l * ρ k) (turned f t z) • d) → ∃ u, 0 ≤ u ∧ u ≤ T ∧ y < ∫ z, |mean O (V z u (seen Φ z)) - mean O (seen Φ z)| ∂(area κ) := by
  obtain ⟨L, hL⟩ := laws cont sym f
  set S := (∑ k, ρ k ^ 2) * N + 1 with hS
  have S0 : 0 < S := by positivity
  set η := m / (4 * M) with hη
  have η0 : 0 < η := by positivity
  set Λ := √(S / (η * m)) with hΛ
  have Λ0 : 0 < Λ := Real.sqrt_pos.mpr (by positivity)
  have Λ2 : Λ ^ 2 = S / (η * m) := Real.sq_sqrt (by positivity)
  set μ := √(m / 4) with hμ
  have μ0 : 0 < μ := Real.sqrt_pos.mpr (by positivity)
  have μ2 : μ ^ 2 = m / 4 := Real.sq_sqrt (by positivity)
  obtain ⟨T, c, T0, c0, least⟩ := gain_least (O := O) cont start law hL un Λ μ0
  refine ⟨η * c * m / (2 * T), T, by positivity, T0, fun l Φ st V hV => ?_⟩
  set r : κ → ℝ := fun k => l * ρ k with hr
  set a : (κ → ℂ) → κ → ℂ := fun z k => r k * z k with ha
  have same : ∀ z, V z = L (a z) := fun z => Lawstands.one_law (hV z) (by simpa only [wave_field] using hL (a z))
  simp only [same]
  have adds := st.one.summable
  obtain ⟨iG, eG⟩ := change_adds (O := O) (Φ := Φ) cont start hL adds r T0.le
  set G : (κ → ℂ) → ℝ := fun z => gain O L T (a z, seen Φ z) with hG
  by_contra no
  push_neg at no
  have up : ∫ z, G z ∂(area κ) ≤ η * c * m / (2 * T) * T := by
    rw [show ∫ z, G z ∂(area κ) = _ from eG]
    have k := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (f := fun t => ∫ z, |mean O (L (a z) t (seen Φ z)) - mean O (seen Φ z)| ∂(area κ)) (C := η * c * m / (2 * T)) fun t ht => by
      rw [Set.uIoc_of_le T0.le] at ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      exact no t ht.1.le ht.2
    rw [sub_zero, abs_of_pos T0] at k
    exact (le_abs_self _).trans k
  have sq : Integrable (fun z => ‖seen Φ z‖ ^ 2) (area κ) := (Asklight.seen_norm adds).1.integrable_norm_pow two_ne_zero
  have sq1 : ∫ z, ‖seen Φ z‖ ^ 2 ∂(area κ) = 1 := (Asklight.seen_norm adds).2.trans st.one.tsum_eq
  have waves := fun k => wave_mean st.tame st.len k
  have iS : Integrable (fun z => ∑ k, r k ^ 2 * (‖z k‖ ^ 2 * ‖seen Φ z‖ ^ 2)) (area κ) := integrable_finset_sum _ fun k _ => (waves k).1.const_mul _
  have eS : ∫ z, ∑ k, r k ^ 2 * (‖z k‖ ^ 2 * ‖seen Φ z‖ ^ 2) ∂(area κ) ≤ S := by
    rw [integral_finset_sum _ fun k _ => (waves k).1.const_mul _]
    have : ∑ k, ∫ z, r k ^ 2 * (‖z k‖ ^ 2 * ‖seen Φ z‖ ^ 2) ∂(area κ) ≤ ∑ k, ρ k ^ 2 * N := Finset.sum_le_sum fun k _ => by
      rw [integral_const_mul, (waves k).2]
      have := mul_le_mul_of_nonneg_left (st.few k) (sq_nonneg (ρ k))
      calc r k ^ 2 * (quanta Φ k + 1) = ρ k ^ 2 * (l ^ 2 * (quanta Φ k + 1)) := by rw [hr]; ring
        _ ≤ _ := this
    rw [← Finset.sum_mul] at this
    linarith
  have point : ∀ z, field r z ^ 2 * ‖seen Φ z‖ ^ 2 ≤ μ ^ 2 * ‖seen Φ z‖ ^ 2 + η * (field r z ^ 4 * ‖seen Φ z‖ ^ 2) + 1 / (4 * η * Λ ^ 2) * (∑ k, r k ^ 2 * (‖z k‖ ^ 2 * ‖seen Φ z‖ ^ 2)) + 1 / (4 * η * c) * G z := fun z => by
    have w0 : wave f (a z) 0 = field r z := by rw [← wave_field, Lightclock.turned_zero]
    have k := weight_split (F := field r z) (A := ‖a z‖) (G := G z) (w := ‖seen Φ z‖ ^ 2) (μ := μ) η0 Λ0 c0 (intervalIntegral.integral_nonneg T0.le fun _ _ => abs_nonneg _) (sq_nonneg _) fun h1 h2 => least (a z) (seen Φ z) h1 (by rwa [w0])
    refine k.trans (add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _) _)
    refine (mul_le_mul_of_nonneg_right (size_sum (a z)) (sq_nonneg _)).trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ha]
    show ‖(r k : ℂ) * z k‖ ^ 2 * _ = _
    rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc]
  have i1 := sq.const_mul (μ ^ 2)
  have i2 := st.adds.const_mul η
  have i3 := iS.const_mul (1 / (4 * η * Λ ^ 2))
  have i4 := iG.const_mul (1 / (4 * η * c))
  have i12 : Integrable (fun z => μ ^ 2 * ‖seen Φ z‖ ^ 2 + η * (field r z ^ 4 * ‖seen Φ z‖ ^ 2)) (area κ) := i1.add i2
  have i123 : Integrable (fun z => μ ^ 2 * ‖seen Φ z‖ ^ 2 + η * (field r z ^ 4 * ‖seen Φ z‖ ^ 2) + 1 / (4 * η * Λ ^ 2) * (∑ k, r k ^ 2 * (‖z k‖ ^ 2 * ‖seen Φ z‖ ^ 2))) (area κ) := i12.add i3
  have total := integral_mono (Lightforce.field_overlaps st.tame r).1 (i123.add i4) point
  have split : ∫ z, (μ ^ 2 * ‖seen Φ z‖ ^ 2 + η * (field r z ^ 4 * ‖seen Φ z‖ ^ 2) + 1 / (4 * η * Λ ^ 2) * (∑ k, r k ^ 2 * (‖z k‖ ^ 2 * ‖seen Φ z‖ ^ 2)) + 1 / (4 * η * c) * G z) ∂(area κ) = μ ^ 2 * 1 + η * ∫ z, field r z ^ 4 * ‖seen Φ z‖ ^ 2 ∂(area κ) + 1 / (4 * η * Λ ^ 2) * (∫ z, ∑ k, r k ^ 2 * (‖z k‖ ^ 2 * ‖seen Φ z‖ ^ 2) ∂(area κ)) + 1 / (4 * η * c) * ∫ z, G z ∂(area κ) := by
    rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, sq1]
  have total' := (st.low.trans total).trans_eq split
  have b1 : η * ∫ z, field r z ^ 4 * ‖seen Φ z‖ ^ 2 ∂(area κ) ≤ m / 4 := (mul_le_mul_of_nonneg_left st.high η0.le).trans_eq (by rw [hη]; field_simp)
  have b2 : 1 / (4 * η * Λ ^ 2) * (∫ z, ∑ k, r k ^ 2 * (‖z k‖ ^ 2 * ‖seen Φ z‖ ^ 2) ∂(area κ)) ≤ m / 4 := (mul_le_mul_of_nonneg_left eS (by positivity)).trans_eq (by rw [Λ2]; field_simp)
  have b3 : 1 / (4 * η * c) * ∫ z, G z ∂(area κ) ≤ m / 8 := (mul_le_mul_of_nonneg_left up (by positivity)).trans_eq (by field_simp; norm_num)
  rw [μ2] at total'
  linarith

/-- **The states that are found change in the same way.** `b z` bounds the error of Schrödinger's equation after the time `u`, as in `Timeandchange.Shown`. If the laws change the mean value of `O` by more than `y` and the error is small, then the mean value of `O` in the states of the matter that are found along the course of the light changes by more than `y / 2`. -/
theorem found_swing {V : (κ → ℂ) → W ≃ₗᵢ[ℂ] W} (one : HasSum (fun n => ‖Φ n‖ ^ 2) 1) {E u y s : ℝ} (s0 : 0 < s) {b : (κ → ℂ) → ℝ} (ib : Integrable b (area κ)) (ae : ∀ᵐ z ∂(area κ), ‖turn (-E * u) • seen Φ (turned f u z) - V z (seen Φ z)‖ ^ 2 ≤ b z) (le : ∫ z, b z ∂(area κ) ≤ s ^ 2) (small : 4 * (‖O‖ * s) ≤ y) (moves : y < ∫ z, |mean O (V z (seen Φ z)) - mean O (seen Φ z)| ∂(area κ)) :
    y / 2 < ∫ z, |mean O (seen Φ (turned f u z)) - mean O (seen Φ z)| ∂(area κ) := by
  have mx := Reallight.seen_meas one.summable
  have sq : Integrable (fun z => ‖seen Φ z‖ ^ 2) (area κ) := (Asklight.seen_norm one.summable).1.integrable_norm_pow two_ne_zero
  have sq1 : ∫ z, ‖seen Φ z‖ ^ 2 ∂(area κ) = 1 := (Asklight.seen_norm one.summable).2.trans one.tsum_eq
  have keeps := Lightclock.turned_keeps f u
  have sq' : Integrable (fun z => ‖seen Φ (turned f u z)‖ ^ 2) (area κ) := keeps.integrable_comp_of_integrable sq
  have sq1' : ∫ z, ‖seen Φ (turned f u z)‖ ^ 2 ∂(area κ) = 1 := by
    have := integral_map (μ := area κ) keeps.measurable.aemeasurable (f := fun z => ‖seen Φ z‖ ^ 2) (by rw [keeps.map_eq]; exact sq.aestronglyMeasurable)
    rw [keeps.map_eq, sq1] at this
    exact this.symm
  have O0 := norm_nonneg O
  have iF : Integrable (fun z => |mean O (seen Φ (turned f u z)) - mean O (seen Φ z)|) (area κ) :=
    ((sq'.add sq).const_mul ‖O‖).mono' (((mean_cont O).comp_stronglyMeasurable (mx.comp_measurable keeps.measurable)).sub ((mean_cont O).comp_stronglyMeasurable mx)).norm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_abs]
      show _ ≤ ‖O‖ * (‖seen Φ (turned f u z)‖ ^ 2 + ‖seen Φ z‖ ^ 2)
      have := abs_sub (mean O (seen Φ (turned f u z))) (mean O (seen Φ z))
      linarith [mean_small O (seen Φ (turned f u z)), mean_small O (seen Φ z)])
  have iR : Integrable (fun z => ‖O‖ * (s / 2 * (‖seen Φ (turned f u z)‖ ^ 2 + ‖seen Φ z‖ ^ 2) + 1 / s * b z)) (area κ) := (((sq'.add sq).const_mul (s / 2)).add (ib.const_mul (1 / s))).const_mul _
  have point : ∀ᵐ z ∂(area κ), |mean O (V z (seen Φ z)) - mean O (seen Φ z)| ≤ |mean O (seen Φ (turned f u z)) - mean O (seen Φ z)| + ‖O‖ * (s / 2 * (‖seen Φ (turned f u z)‖ ^ 2 + ‖seen Φ z‖ ^ 2) + 1 / s * b z) := by
    filter_upwards [ae] with z hz
    have a := mean_near O (V z (seen Φ z)) (turn (-E * u) • seen Φ (turned f u z))
    rw [mean_smul, OneTime.turn_norm, one_pow, one_mul, norm_smul, OneTime.turn_norm, one_mul, LinearIsometryEquiv.norm_map, norm_sub_rev] at a
    set p := ‖seen Φ (turned f u z)‖
    set q := ‖seen Φ z‖
    set e := ‖turn (-E * u) • seen Φ (turned f u z) - V z (seen Φ z)‖
    have k : (q + p) * e ≤ s / 2 * (p ^ 2 + q ^ 2) + 1 / s * b z := by
      have k1 : (q + p) * e ≤ s / 4 * (q + p) ^ 2 + 1 / s * e ^ 2 := by
        have : s / 4 * (q + p) ^ 2 + 1 / s * e ^ 2 - (q + p) * e = (s * (q + p) / 2 - e) ^ 2 / s := by field_simp; ring
        have : 0 ≤ (s * (q + p) / 2 - e) ^ 2 / s := by positivity
        linarith
      have k2 := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 1 / s)
      nlinarith [mul_nonneg s0.le (sq_nonneg (q - p))]
    have := abs_sub_le (mean O (V z (seen Φ z))) (mean O (seen Φ (turned f u z))) (mean O (seen Φ z))
    linarith [a.trans (mul_le_mul_of_nonneg_left k O0)]
  have total := integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _) (iF.add iR) point
  have j1 : Integrable (fun z => s / 2 * (‖seen Φ (turned f u z)‖ ^ 2 + ‖seen Φ z‖ ^ 2)) (area κ) := (sq'.add sq).const_mul _
  have split : ∫ z, (|mean O (seen Φ (turned f u z)) - mean O (seen Φ z)| + ‖O‖ * (s / 2 * (‖seen Φ (turned f u z)‖ ^ 2 + ‖seen Φ z‖ ^ 2) + 1 / s * b z)) ∂(area κ) = ∫ z, |mean O (seen Φ (turned f u z)) - mean O (seen Φ z)| ∂(area κ) + ‖O‖ * (s / 2 * (1 + 1) + 1 / s * ∫ z, b z ∂(area κ)) := by
    rw [integral_add iF iR, integral_const_mul, integral_add j1 (ib.const_mul _), integral_const_mul, integral_const_mul, integral_add sq' sq, sq1, sq1']
  have le' : 1 / s * ∫ z, b z ∂(area κ) ≤ s := (mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by field_simp)
  have k := mul_le_mul_of_nonneg_left le' O0
  have t := total.trans_eq split
  linarith

end light

#print axioms mean_small
#print axioms mean_smul
#print axioms mean_cont
#print axioms mean_near
#print axioms change_cont
#print axioms gain_cont
#print axioms gain_mono
#print axioms gain_smul
#print axioms gain_least
#print axioms wave_mean
#print axioms square_split
#print axioms weight_split
#print axioms size_sum
#print axioms change_adds
#print axioms laws_swing
#print axioms found_swing
end Mustswing
