import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Ringed

/- **The rings move forever.** The waves on the rings and the heavy clocks between them obey a law with bounded forces. So there is a motion for all times, whatever the waves are at the start and however heavy the clocks are. The file first proves this for any law with bounded and smooth forces. Then it shows that the speed of light at the mirror does not change along the motion. If it is positive at the start, light never comes to a halt at any ring and the energy of the waves stays below a fixed bound. -/
namespace Forever
open Filter Topology MeasureTheory

section general
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} {D : ℝ} (x₀ : E)

/-- Better and better approximations to the motion with the velocity `F`. -/
noncomputable def tries (F : E → E) (x₀ : E) : ℕ → ℝ → E
  | 0 => fun _ => x₀
  | k + 1 => fun t => x₀ + ∫ s in (0 : ℝ)..t, F (tries F x₀ k s)

theorem grow {f : ℝ → E} {c l T : ℝ} (c0 : 0 ≤ c) (l0 : 0 < l) (h : ∀ s, |s| ≤ T → ‖f s‖ ≤ c * Real.cosh (l * s)) {t : ℝ} (ht : |t| ≤ T) : ‖∫ s in (0 : ℝ)..t, f s‖ ≤ c / l * Real.cosh (l * t) := by
  have q : ∫ s in (0 : ℝ)..t, c * Real.cosh (l * s) = c / l * Real.sinh (l * t) := by
    have d : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun s => c / l * Real.sinh (l * s)) (c * Real.cosh (l * s)) s := fun s _ => by
      refine (((Real.hasDerivAt_sinh _).comp s ((hasDerivAt_id s).const_mul l)).const_mul (c / l)).congr_deriv ?_
      field_simp
      rfl
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  refine (intervalIntegral.norm_integral_le_abs_of_norm_le (g := fun s => c * Real.cosh (l * s)) ?_ (Continuous.intervalIntegrable (by fun_prop) _ _)).trans ?_
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun s hs => h s (le_trans ?_ ht))
    rcases Set.mem_uIoc.mp hs with ⟨a, b⟩ | ⟨a, b⟩
    · rw [abs_of_pos a]; exact b.trans (le_abs_self t)
    · rw [abs_of_nonpos b]; exact (neg_le_neg a.le).trans (neg_le_abs t)
  · rw [q, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c / l)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_le]
    constructor
    · have := Real.cosh_add_sinh (l * t)
      linarith [Real.exp_pos (l * t)]
    · exact (Real.sinh_lt_cosh _).le

variable (cF : Continuous F) (le : ∀ x, ‖F x‖ ≤ D)
include cF

theorem tries_flows : ∀ k, Continuous (tries F x₀ k)
  | 0 => continuous_const
  | k + 1 => continuous_const.add (intervalIntegral.continuous_primitive (fun _ _ => (cF.comp (tries_flows k)).intervalIntegrable _ _) 0)

omit cF in
include le in
theorem tries_near (k : ℕ) (t : ℝ) : ‖tries F x₀ k t‖ ≤ ‖x₀‖ + D * |t| := by
  have D0 : 0 ≤ D := (norm_nonneg _).trans (le x₀)
  cases k with
  | zero => exact le_add_of_nonneg_right (by positivity)
  | succ k =>
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    have := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s => F (tries F x₀ k s)) (a := 0) (b := t) fun s _ => le _
    rwa [sub_zero] at this

variable (lip : ∀ r : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x - F y‖ ≤ K * ‖x - y‖)
include le lip

theorem tries_step (T : ℝ) : ∃ K l A : ℝ, 0 ≤ K ∧ 0 < l ∧ 0 ≤ A ∧ (∀ x y, ‖x‖ ≤ ‖x₀‖ + D * T → ‖y‖ ≤ ‖x₀‖ + D * T → ‖F x - F y‖ ≤ K * ‖x - y‖) ∧ ∀ k t, |t| ≤ T → ‖tries F x₀ (k + 1) t - tries F x₀ k t‖ ≤ A * Real.cosh (l * t) * (1 / 2) ^ k := by
  have D0 : 0 ≤ D := (norm_nonneg _).trans (le x₀)
  obtain ⟨K, K0, hK⟩ := lip (‖x₀‖ + D * T)
  refine ⟨K, 2 * K + 1, D / (2 * K + 1), K0, by positivity, by positivity, hK, fun k => ?_⟩
  induction k with
  | zero =>
    intro t ht
    rw [pow_zero, mul_one]
    show ‖x₀ + (∫ s in (0 : ℝ)..t, F x₀) - x₀‖ ≤ _
    rw [add_sub_cancel_left]
    exact grow D0 (by positivity) (fun s _ => (le x₀).trans (le_mul_of_one_le_right D0 (Real.one_le_cosh _))) ht
  | succ k ih =>
    intro t ht
    have c : ∀ k, IntervalIntegrable (fun s => F (tries F x₀ k s)) volume 0 t := fun k => (cF.comp (tries_flows x₀ cF k)).intervalIntegrable 0 t
    show ‖x₀ + (∫ s in (0 : ℝ)..t, F (tries F x₀ (k + 1) s)) - (x₀ + ∫ s in (0 : ℝ)..t, F (tries F x₀ k s))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (c (k + 1)) (c k)]
    refine (grow (c := K * (D / (2 * K + 1) * (1 / 2) ^ k)) (l := 2 * K + 1) (T := T) (by positivity) (by positivity) (fun s hs => ?_) ht).trans ?_
    · have near := fun k => (tries_near x₀ le k s).trans (add_le_add_left (mul_le_mul_of_nonneg_left hs D0) _)
      refine (hK _ _ (near _) (near _)).trans ((mul_le_mul_of_nonneg_left (ih s hs) K0).trans (le_of_eq ?_))
      ring
    · have a : K / (2 * K + 1) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
      have b : 0 ≤ D / (2 * K + 1) * (1 / 2) ^ k * Real.cosh ((2 * K + 1) * t) := mul_nonneg (by positivity) (Real.cosh_pos _).le
      have := mul_le_mul_of_nonneg_right a b
      calc _ = K / (2 * K + 1) * (D / (2 * K + 1) * (1 / 2) ^ k * Real.cosh ((2 * K + 1) * t)) := by ring
        _ ≤ _ := this
        _ = _ := by ring

/-- **A law with bounded forces has a motion for all times**, from any start. -/
theorem forever [CompleteSpace E] : ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t, HasDerivAt x (F (x t)) t := by
  have D0 : 0 ≤ D := (norm_nonneg _).trans (le x₀)
  have half : (1 / 2 : ℝ) < 1 := by norm_num
  have cau : ∀ t, CauchySeq fun k => tries F x₀ k t := fun t => by
    obtain ⟨K, l, A, -, -, -, -, h⟩ := tries_step x₀ cF le lip |t|
    exact cauchySeq_of_le_geometric _ _ half fun k => by rw [dist_eq_norm, norm_sub_rev]; exact h k t le_rfl
  choose x hx using fun t => cauchySeq_tendsto_of_complete (cau t)
  have near : ∀ T, ∃ B, 0 ≤ B ∧ ∀ k t, |t| ≤ T → ‖tries F x₀ k t - x t‖ ≤ B * (1 / 2) ^ k := fun T => by
    obtain ⟨K, l, A, -, l0, A0, -, h⟩ := tries_step x₀ cF le lip T
    refine ⟨2 * (A * Real.cosh (l * T)), mul_nonneg two_pos.le (mul_nonneg A0 (Real.cosh_pos _).le), fun k t ht => ?_⟩
    have a := dist_le_of_le_geometric_of_tendsto (1 / 2) (A * Real.cosh (l * T)) half (f := fun k => tries F x₀ k t) (fun k => by
      rw [dist_eq_norm, norm_sub_rev]
      refine (h k t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr ?_) A0) (by positivity))
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (ht.trans (le_abs_self T)) (abs_nonneg _)) (hx t) k
    rw [dist_eq_norm] at a
    exact a.trans (le_of_eq (by ring))
  have bound : ∀ t, ‖x t‖ ≤ ‖x₀‖ + D * |t| := fun t => le_of_tendsto (hx t).norm (Eventually.of_forall fun k => tries_near x₀ le k t)
  have small : ∀ B : ℝ, Tendsto (fun k : ℕ => B * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := fun B => by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) half).const_mul B
  have cx : Continuous x := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨B, B0, hB⟩ := near (|t| + 1)
    refine continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu => ?_
    obtain ⟨ε, ε0, hε⟩ := Metric.mem_uniformity_dist.mp hu
    obtain ⟨k, hk⟩ := ((small B).eventually_lt_const ε0).exists
    refine ⟨Metric.ball t 1, Metric.ball_mem_nhds t one_pos, tries F x₀ k, (tries_flows x₀ cF k).continuousAt, fun y hy => hε ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    refine (hB k y ?_).trans_lt hk
    have := Metric.mem_ball.mp hy
    rw [Real.dist_eq] at this
    linarith [abs_sub_abs_le_abs_sub y t]
  have cFx : Continuous fun s => F (x s) := cF.comp cx
  have whole : ∀ t, x t = x₀ + ∫ s in (0 : ℝ)..t, F (x s) := fun t => by
    obtain ⟨B, B0, hB⟩ := near |t|
    obtain ⟨K, K0, hK⟩ := lip (‖x₀‖ + D * |t|)
    refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (hx t)) (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (small (K * B * |t|))))
    show ‖x₀ + (∫ s in (0 : ℝ)..t, F (tries F x₀ k s)) - (x₀ + ∫ s in (0 : ℝ)..t, F (x s))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (f := fun s => F (tries F x₀ k s)) ((cF.comp (tries_flows x₀ cF k)).intervalIntegrable _ _) (cFx.intervalIntegrable _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s => F (tries F x₀ k s) - F (x s)) (a := 0) (b := t) (C := K * (B * (1 / 2) ^ k)) fun s hs => by
      have st : |s| ≤ |t| := by
        rcases Set.mem_uIoc.mp hs with ⟨a, b⟩ | ⟨a, b⟩
        · rw [abs_of_pos a]; exact b.trans (le_abs_self t)
        · rw [abs_of_nonpos b]; exact (neg_le_neg a.le).trans (neg_le_abs t)
      have up := add_le_add_left (mul_le_mul_of_nonneg_left st D0) ‖x₀‖
      exact (hK _ _ ((tries_near x₀ le k s).trans up) ((bound s).trans up)).trans (mul_le_mul_of_nonneg_left (hB k s st) K0)
    rw [sub_zero] at this
    exact this.trans (le_of_eq (by ring))
  refine ⟨x, by rw [whole 0, intervalIntegral.integral_same, add_zero], fun t => ?_⟩
  have h := ((cFx.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add x₀
  exact h.congr_of_eventuallyEq (Eventually.of_forall whole)
end general

section rings
open Finset hiding ext
open Rings Escort Ringed
variable {d : ℝ} (d0 : 0 < d) {n : ℕ} (m : ℕ → ℝ)

theorem both {ψ p : ℝ → Fin n → ℝ} {v u : Fin n → ℝ} {t : ℝ} (a : ∀ i, HasDerivAt (fun t => ψ t i) (v i) t) (b : ∀ i, HasDerivAt (fun t => p t i) (u i) t) : HasDerivAt (fun t => (ψ t, p t)) (v, u) t := by
  have q : ∀ {f : ℝ → Fin n → ℝ} {v : Fin n → ℝ}, (∀ i, HasDerivAt (fun t => f t i) (v i) t) → HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) t := fun {f v} h =>
    hasFDerivAt_pi'' fun i => (h i).hasFDerivAt.congr_fderiv (by ext; simp)
  exact ((q a).prodMk (q b)).hasDerivAt.congr_deriv (by simp)

theorem ext_smooth (j : ℕ) : ContDiff ℝ 1 fun x : Fin n → ℝ => ext x j := by
  unfold ext
  split_ifs
  · exact contDiff_apply ℝ ℝ _
  · exact contDiff_const

theorem above_smooth (i : ℕ) : ContDiff ℝ 1 fun x : (Fin n → ℝ) × (Fin n → ℝ) => above d n (ext x.1) (ext x.2) i := by
  have a := fun j => (ext_smooth (n := n) j).comp (contDiff_fst (𝕜 := ℝ) (F := Fin n → ℝ))
  have b := fun j => (ext_smooth (n := n) j).comp (contDiff_snd (𝕜 := ℝ) (E := Fin n → ℝ))
  exact ContDiff.sum fun j _ => (contDiff_const.mul ((b j).pow 2)).add (contDiff_const.mul (((a (j + 1)).sub (a j)).pow 2))

theorem slow_smooth (i : ℕ) : ContDiff ℝ 1 fun x : (Fin n → ℝ) × (Fin n → ℝ) => slow d n (ext x.1) (ext x.2) i :=
  ((above_smooth i).neg.sub ((ext_smooth i).comp contDiff_fst)).exp

theorem speed_smooth (j : ℕ) : ContDiff ℝ 1 fun x : (Fin n → ℝ) × (Fin n → ℝ) => speed d n m (ext x.1) (ext x.2) j :=
  (above_smooth 0).neg.exp.sub (ContDiff.sum fun i _ => contDiff_const.mul (slow_smooth i))

/-- The velocity of the waves: the law of the rings. -/
noncomputable def drive (d : ℝ) (m : ℕ → ℝ) (x : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) := (fun i => rise d n m (ext x.1) (ext x.2) i, fun i => push d n m (ext x.1) (ext x.2) i / wt d i)

theorem drive_smooth : ContDiff ℝ 1 (drive (n := n) d m) := by
  have a := fun j => (ext_smooth (n := n) j).comp (contDiff_fst (𝕜 := ℝ) (F := Fin n → ℝ))
  have b := fun j => (ext_smooth (n := n) j).comp (contDiff_snd (𝕜 := ℝ) (E := Fin n → ℝ))
  have f : ∀ j, ContDiff ℝ 1 fun x : (Fin n → ℝ) × (Fin n → ℝ) => flux d n m (ext x.1) (ext x.2) j := fun j => (contDiff_const.mul (speed_smooth m j)).mul ((a j).sub (a (j - 1)))
  unfold drive
  refine ContDiff.prodMk (contDiff_pi.mpr fun i => ?_) (contDiff_pi.mpr fun i => ?_)
  · exact (speed_smooth m _).mul (b i)
  · exact (((f _).sub (f _)).add ((contDiff_const.mul (slow_smooth _)).div_const _)).div_const _

include d0 in
theorem drive_le : ∃ D, ∀ x : (Fin n → ℝ) × (Fin n → ℝ), ‖drive d m x‖ ≤ D := by
  have f := rings_force (n := n) d0 m
  choose A hA using fun i => (f.up i).2
  choose B hB using fun i => (f.along i).2
  have A0 : ∀ i, 0 ≤ A i := fun i => (abs_nonneg _).trans (hA i 0 0)
  have B0 : ∀ i, 0 ≤ B i := fun i => (abs_nonneg _).trans (hB i 0 0)
  have w := fun i : Fin n => wt_pos d0 i
  have C0 : 0 ≤ ∑ i, (A i + B i) / (2 * wt d i) := sum_nonneg fun i _ => div_nonneg (add_nonneg (A0 i) (B0 i)) (by linarith [w i])
  have part : ∀ i, (A i + B i) / (2 * wt d i) ≤ ∑ i, (A i + B i) / (2 * wt d i) := fun i => single_le_sum (f := fun i : Fin n => (A i + B i) / (2 * wt d i)) (fun i _ => div_nonneg (add_nonneg (A0 i) (B0 i)) (by linarith [w i])) (mem_univ i)
  refine ⟨∑ i, (A i + B i) / (2 * wt d i), fun x => max_le ((pi_norm_le_iff_of_nonneg C0).mpr fun i => le_trans ?_ (part i)) ((pi_norm_le_iff_of_nonneg C0).mpr fun i => le_trans ?_ (part i))⟩
  · have h := hB i x.1 x.2
    rw [abs_mul, abs_of_pos (by linarith [w i] : 0 < 2 * wt d i)] at h
    rw [le_div_iff₀ (by linarith [w i]), mul_comm]
    exact h.trans (le_add_of_nonneg_left (A0 i))
  · have h := hA i x.1 x.2
    rw [abs_neg, abs_mul, abs_two] at h
    show |push d n m (ext x.1) (ext x.2) i / wt d i| ≤ _
    rw [abs_div, abs_of_pos (w i), div_le_div_iff₀ (w i) (by linarith [w i])]
    nlinarith [w i, B0 i]

/-- A motion of the waves on the rings, for all times. -/
structure Rolls (d : ℝ) (m : ℕ → ℝ) (ψ p : ℝ → Fin n → ℝ) : Prop where
  high : ∀ i t, HasDerivAt (fun t => ψ t i) (rise d n m (ext (ψ t)) (ext (p t)) i) t
  fast : ∀ i t, HasDerivAt (fun t => p t i) (push d n m (ext (ψ t)) (ext (p t)) i / wt d i) t

include d0 in
/-- **The waves and the heavy clocks have a motion for all times**, whatever the waves are at the start and however heavy the clocks are. -/
theorem rolls (ψ₀ p₀ : Fin n → ℝ) : ∃ ψ p : ℝ → Fin n → ℝ, ψ 0 = ψ₀ ∧ p 0 = p₀ ∧ Rolls d m ψ p := by
  obtain ⟨D, hD⟩ := drive_le (n := n) d0 m
  have s := drive_smooth (n := n) (d := d) m
  obtain ⟨x, x0, hx⟩ := forever (ψ₀, p₀) s.continuous hD fun r => by
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : (Fin n → ℝ) × (Fin n → ℝ)) r).exists_bound_of_continuousOn (s.continuous_fderiv le_rfl).continuousOn
    refine ⟨max K 0, le_max_right _ _, fun x y hx hy => ?_⟩
    exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le (fun z _ => (s.differentiable le_rfl) z) (fun z hz => (hK z hz).trans (le_max_left _ _)) (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)
  refine ⟨fun t => (x t).1, fun t => (x t).2, congrArg Prod.fst x0, congrArg Prod.snd x0, fun i t => ?_, fun i t => ?_⟩
  · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))).hasFDerivAt).comp_hasDerivAt t (hx t)
  · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))).hasFDerivAt).comp_hasDerivAt t (hx t)

variable {m} {ψ p : ℝ → Fin n → ℝ} (h : Rolls d m ψ p)
include d0 h

/-- **The speed of light at the mirror does not change.** It is the energy of the whole. -/
theorem light_same (t : ℝ) : speed d n m (ext (ψ t)) (ext (p t)) n = speed d n m (ext (ψ 0)) (ext (p 0)) n := by
  have s := (speed_smooth (n := n) (d := d) m n).neg.differentiable le_rfl
  refine is_const_of_deriv_eq_zero (f := fun t => speed d n m (ext (ψ t)) (ext (p t)) n) (𝕜 := ℝ) ?_ ?_ t 0
  all_goals
    have all : ∀ t, HasDerivAt (fun t => speed d n m (ext (ψ t)) (ext (p t)) n) 0 t := fun t => by
      have a : HasDerivAt (fun t => (ψ t, p t)) (drive d m (ψ t, p t)) t := both (h.high · t) (h.fast · t)
      obtain ⟨V, b⟩ : ∃ V, HasFDerivAt (fun x : (Fin n → ℝ) × (Fin n → ℝ) => -speed d n m (ext x.1) (ext x.2) n) V (ψ t, p t) := ⟨_, (s (ψ t, p t)).hasFDerivAt⟩
      have b' : HasFDerivAt (fun x : (Fin n → ℝ) × (Fin n → ℝ) => -speed d n m (ext x.1) (ext x.2) n) V ((ψ t, p t) + (0 : ℝ) • drive d m (ψ t, p t)) := by rwa [zero_smul, add_zero]
      have c := b.comp_hasDerivAt t a
      have line : HasDerivAt (fun h : ℝ => (ψ t, p t) + h • drive d m (ψ t, p t)) (drive d m (ψ t, p t)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (drive d m (ψ t, p t))).const_add (ψ t, p t)
      have e := (rings_force (n := n) d0 m).moves (ψ t) (p t) (drive d m (ψ t, p t)).1 (drive d m (ψ t, p t)).2
      have f := b'.comp_hasDerivAt (0 : ℝ) line
      have g := f.unique e
      rw [g] at c
      refine (c.fun_neg.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      · rw [← sum_add_distrib, neg_eq_zero]
        refine sum_eq_zero fun i _ => ?_
        have := (wt_pos d0 i).ne'
        show -(2 * push d n m (ext (ψ t)) (ext (p t)) i) * rise d n m (ext (ψ t)) (ext (p t)) i + 2 * wt d i * rise d n m (ext (ψ t)) (ext (p t)) i * (push d n m (ext (ψ t)) (ext (p t)) i / wt d i) = 0
        field_simp
        ring
      · simp
  · exact fun t => (all t).differentiableAt
  · exact fun t => (all t).deriv

/-- **Light never comes to a halt.** If the speed of light at the mirror is positive at the start, then at all times the speed of light on each ring is at least this large, and the energy of the waves stays below a fixed bound. -/
theorem no_halt (m0 : ∀ i, 0 ≤ m i) (L0 : 0 < speed d n m (ext (ψ 0)) (ext (p 0)) n) (t : ℝ) :
    (∀ j, j ≤ n → speed d n m (ext (ψ 0)) (ext (p 0)) n ≤ speed d n m (ext (ψ t)) (ext (p t)) j ∧ speed d n m (ext (ψ t)) (ext (p t)) j ≤ 1) ∧ above d n (ext (ψ t)) (ext (p t)) 0 ≤ -Real.log (speed d n m (ext (ψ 0)) (ext (p 0)) n) := by
  have pos : ∀ i, 0 ≤ m i * slow d n (ext (ψ t)) (ext (p t)) i := fun i => mul_nonneg (m0 i) (slow_pos _ _ _).le
  rw [← light_same d0 h t] at L0 ⊢
  refine ⟨fun j jn => ⟨sub_le_sub_left (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr jn) fun i _ _ => pos i) _, (sub_le_self _ (sum_nonneg fun i _ => pos i)).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (above_pos d0 _ _ _)))⟩, ?_⟩
  have := Real.log_le_log L0 (sub_le_self _ (sum_nonneg fun i _ => pos i) : _ ≤ Real.exp (-above d n (ext (ψ t)) (ext (p t)) 0))
  rw [Real.log_exp] at this
  linarith
end rings

#print axioms grow
#print axioms tries_flows
#print axioms tries_near
#print axioms tries_step
#print axioms forever
#print axioms both
#print axioms ext_smooth
#print axioms above_smooth
#print axioms slow_smooth
#print axioms speed_smooth
#print axioms drive_smooth
#print axioms drive_le
#print axioms rolls
#print axioms light_same
#print axioms no_halt
end Forever
