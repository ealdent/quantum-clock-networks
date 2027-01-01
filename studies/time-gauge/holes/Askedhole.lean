import Askedevery
import Dustroad

/- **Inside of a black hole: every state without time, asked only for the sizes of space.**

Here `Askedevery` is applied to every content that does not act back on the black hole (`Timeinside.Within`), behind the horizon.

**What is proved.** There is a window with two slopes and the weight one (`shape`), and it can be made narrow (`sight`). With a window of the width `δ` the errors of all answers together, with the weights of the answers, are at most `C N (δ ^ 2 + 1 / (κ δ ^ 2) ^ 2)` (`every_answer`). `C` depends on the content and on the ranges, and not on `κ`, `δ` or the state. With `δ = κ ^ (-1/3)` the bound goes to zero like `κ ^ (-2/3)`. In each black hole and for each beginning there is a life by Schrödinger's equation (`life`), so the statement is not empty.

What this does not show. What `Askedevery` lists. The content does not change the path of the black hole. Heavy matter is treated in `Heavyinside`, for states that are quick waves. -/
namespace Askedhole
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Everyinside Timeinside Bodyinside Askedsizes Askedall Askedevery Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- What lies outside of a window counts for nothing. -/
theorem inner_part {φ : ℝ → ℝ} (φc : Continuous φ) (pos : ∀ u, 0 ≤ φ u) (z : ∀ u, 1 ≤ |u| → φ u = 0) {a b : ℝ} (ab : a ≤ b) : ∫ u in a..b, φ u ≤ ∫ u in (-1 : ℝ)..1, φ u := by
  have i : ∀ x y, IntervalIntegrable φ volume x y := fun x y => φc.intervalIntegrable x y
  have l : ∫ u in (min a (-1))..(-1 : ℝ), φ u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_, intervalIntegral.integral_zero]
    rw [uIcc_of_le (min_le_right _ _)] at hu
    exact z u (le_abs.mpr (Or.inr (by linarith [hu.2])))
  have r : ∫ u in (1 : ℝ)..(max b 1), φ u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_, intervalIntegral.integral_zero]
    rw [uIcc_of_le (le_max_right _ _)] at hu
    exact z u (le_abs.mpr (Or.inl hu.1))
  calc ∫ u in a..b, φ u ≤ ∫ u in (min a (-1))..(max b 1), φ u := intervalIntegral.integral_mono_interval (min_le_left _ _) ab (le_max_left _ _) (Filter.Eventually.of_forall pos) (i _ _)
    _ = (∫ u in (min a (-1))..(-1 : ℝ), φ u) + (∫ u in (-1 : ℝ)..1, φ u) + ∫ u in (1 : ℝ)..(max b 1), φ u := by
        rw [intervalIntegral.integral_add_adjacent_intervals (i _ _) (i _ _), intervalIntegral.integral_add_adjacent_intervals (i _ _) (i _ _)]
    _ = _ := by rw [l, r, zero_add, add_zero]

/-- **There is a window with the weight one.** It is the third power of `1 - u ^ 2`, times a number. -/
theorem shape : ∃ w w₁ w₂ : ℝ → ℝ, Window 1 w w₁ w₂ ∧ ∫ u in (-1 : ℝ)..1, w u ^ 2 = 1 := by
  let m : ℝ → ℝ := fun u => max (1 - u ^ 2) 0
  have mc : Continuous m := by fun_prop
  have out : ∀ u, 1 ≤ |u| → m u = 0 := fun u hu => max_eq_right (by
    have : 1 ≤ u ^ 2 := by
      rw [← sq_abs]
      exact one_le_pow₀ hu
    linarith)
  have d : ∀ u : ℝ, HasDerivAt (fun u => 1 - u ^ 2) (-(2 * u)) u := fun u => by simpa using (hasDerivAt_pow 2 u).const_sub 1
  have d3 : ∀ u, HasDerivAt (fun u => m u ^ 3) (3 * m u ^ 2 * -(2 * u)) u := fun u => by
    have := HasDerivAt.comp u (cube_slope (1 - u ^ 2)) (d u)
    exact this
  have d2 : ∀ u, HasDerivAt (fun u => m u ^ 2) (2 * m u * -(2 * u)) u := fun u => by
    have := HasDerivAt.comp u (square_slope (1 - u ^ 2)) (d u)
    exact this
  have i0 : 0 < ∫ u in (-1 : ℝ)..1, (m u ^ 3) ^ 2 := by
    refine intervalIntegral.integral_pos (by norm_num) ((mc.pow 3).pow 2).continuousOn (fun u _ => by positivity) ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp [m]
  set I := ∫ u in (-1 : ℝ)..1, (m u ^ 3) ^ 2 with hI
  have sI : √I ^ 2 = I := Real.sq_sqrt i0.le
  have s0 : 0 < √I := Real.sqrt_pos.mpr i0
  refine ⟨fun u => (√I)⁻¹ * m u ^ 3, fun u => (√I)⁻¹ * (3 * m u ^ 2 * -(2 * u)), fun u => (√I)⁻¹ * (3 * (2 * m u * -(2 * u)) * -(2 * u) + 3 * m u ^ 2 * -2),
    ⟨by fun_prop, by fun_prop, by fun_prop, fun u => (d3 u).const_mul _, fun u => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩, ?_⟩
  · have l : HasDerivAt (fun u : ℝ => -(2 * u)) (-2) u := by simpa using ((hasDerivAt_id u).const_mul 2).neg
    exact (((d2 u).const_mul 3).mul l).const_mul _
  · simp [out u hu]
  · simp [out u hu]
  · simp [out u hu]
  · simp only [mul_pow]
    rw [intervalIntegral.integral_const_mul]
    show (√I)⁻¹ ^ 2 * (∫ u in (-1 : ℝ)..1, (m u ^ 3) ^ 2) = 1
    rw [← hI, inv_pow, sI, inv_mul_cancel₀ i0.ne']

/-- A window of the width `δ` with the same shape and the same weight. -/
noncomputable def sight (w : ℝ → ℝ) (δ u : ℝ) : ℝ := (√δ)⁻¹ * w (u / δ)

theorem sight_window {w w₁ w₂ : ℝ → ℝ} (W1 : Window 1 w w₁ w₂) {δ : ℝ} (δ0 : 0 < δ) : Window δ (sight w δ) (fun u => δ⁻¹ * sight w₁ δ u) fun u => δ⁻¹ * (δ⁻¹ * sight w₂ δ u) := by
  have far : ∀ u, δ ≤ |u| → 1 ≤ |u / δ| := fun u hu => by
    rw [abs_div, abs_of_pos δ0]
    exact (one_le_div δ0).mpr hu
  have sc : ∀ u : ℝ, HasDerivAt (fun u => u / δ) δ⁻¹ u := fun u => by simpa [one_div] using (hasDerivAt_id u).div_const δ
  have cu : ∀ {f : ℝ → ℝ}, Continuous f → Continuous (sight f δ) := fun hf => continuous_const.mul (hf.comp (by fun_prop))
  have du : ∀ {f f' : ℝ → ℝ}, (∀ u, HasDerivAt f (f' u) u) → ∀ u, HasDerivAt (sight f δ) (δ⁻¹ * sight f' δ u) u := fun {f f'} hf u => by
    refine ((HasDerivAt.comp u (hf (u / δ)) (sc u)).const_mul (√δ)⁻¹).congr_deriv ?_
    unfold sight
    ring
  refine ⟨cu W1.c, continuous_const.mul (cu W1.c₁), continuous_const.mul (continuous_const.mul (cu W1.c₂)), du W1.d, fun u => (du W1.d₁ u).const_mul _, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · rw [sight, W1.zero _ (far u hu), mul_zero]
  · rw [sight, W1.zero₁ _ (far u hu), mul_zero, mul_zero]
  · rw [sight, W1.zero₂ _ (far u hu), mul_zero, mul_zero, mul_zero]

theorem sight_weight {w : ℝ → ℝ} (wc : Continuous w) (z : ∀ u, 1 ≤ |u| → w u = 0) {δ : ℝ} (δ0 : 0 < δ) {a b : ℝ} (ab : a ≤ b) : ∫ u in a..b, sight w δ u ^ 2 ≤ ∫ u in (-1 : ℝ)..1, w u ^ 2 := by
  have e : ∀ u, sight w δ u ^ 2 = δ⁻¹ * w (u / δ) ^ 2 := fun u => by rw [sight, mul_pow, inv_pow, Real.sq_sqrt δ0.le]
  simp only [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div (fun u => w u ^ 2) δ0.ne', smul_eq_mul, inv_mul_cancel_left₀ δ0.ne']
  exact inner_part (wc.pow 2) (fun u => sq_nonneg _) (fun u hu => by rw [z u hu]; norm_num) (by gcongr)

/-- The size of the whole error. -/
theorem size {κ δ T M L Q N A₀ A₁ A₂ : ℝ} (κ0 : 0 < κ) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (N0 : 0 ≤ N) (a0 : 0 ≤ A₀) (a1 : 0 ≤ A₁) (a2 : 0 ≤ A₂) :
    N * (2 * (Q / κ) ^ 2 * (δ⁻¹ ^ 2 * A₁) + 2 * Real.exp 1 * (2 * (Q / κ) ^ 2 * (δ⁻¹ ^ 2 * A₁) + T * (T * (3 * ((Q ^ 2 / κ * M) ^ 2 * (δ⁻¹ ^ 2 * A₁) + Q ^ 2 * ((L * δ) ^ 2 * A₀) + (Q ^ 3 / κ) ^ 2 * (δ⁻¹ ^ 4 * A₂)))))) ≤
      (2 * Q ^ 2 * A₁ + 2 * Real.exp 1 * (2 * Q ^ 2 * A₁ + 3 * T ^ 2 * (Q ^ 4 * M ^ 2 * A₁ + Q ^ 2 * L ^ 2 * A₀ + Q ^ 6 * A₂))) * N * (δ ^ 2 + 1 / (κ * δ ^ 2) ^ 2) := by
  set x := 1 / (κ * δ ^ 2) ^ 2 with hx
  have x0 : 0 ≤ x := by positivity
  have d2 : δ ^ 2 ≤ 1 := pow_le_one₀ δ0.le δ1
  have f1 : ∀ y : ℝ, (y / κ) ^ 2 * (δ⁻¹ ^ 2 * A₁) = y ^ 2 * A₁ * (δ ^ 2 * x) := fun y => by
    rw [hx]
    field_simp
  have f2 : (Q ^ 3 / κ) ^ 2 * (δ⁻¹ ^ 4 * A₂) = Q ^ 6 * A₂ * x := by
    rw [hx]
    field_simp
  have f3 : (Q ^ 2 / κ * M) ^ 2 * (δ⁻¹ ^ 2 * A₁) = Q ^ 4 * M ^ 2 * A₁ * (δ ^ 2 * x) := by
    have := f1 (Q ^ 2 * M)
    rw [show Q ^ 2 / κ * M = Q ^ 2 * M / κ by ring, this]
    ring
  have s1 : δ ^ 2 * x ≤ δ ^ 2 + x := by nlinarith [sq_nonneg δ]
  have s2 : x ≤ δ ^ 2 + x := by nlinarith [sq_nonneg δ]
  have s3 : δ ^ 2 ≤ δ ^ 2 + x := by linarith
  set y := δ ^ 2 + x
  have e0 := Real.exp_pos 1
  have g1 : 2 * (Q / κ) ^ 2 * (δ⁻¹ ^ 2 * A₁) ≤ 2 * Q ^ 2 * A₁ * y := by
    rw [mul_assoc, f1]
    calc 2 * (Q ^ 2 * A₁ * (δ ^ 2 * x)) = 2 * Q ^ 2 * A₁ * (δ ^ 2 * x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left s1 (by positivity)
  have g2 : (Q ^ 2 / κ * M) ^ 2 * (δ⁻¹ ^ 2 * A₁) + Q ^ 2 * ((L * δ) ^ 2 * A₀) + (Q ^ 3 / κ) ^ 2 * (δ⁻¹ ^ 4 * A₂) ≤ (Q ^ 4 * M ^ 2 * A₁ + Q ^ 2 * L ^ 2 * A₀ + Q ^ 6 * A₂) * y := by
    rw [f2, f3]
    have a := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ Q ^ 4 * M ^ 2 * A₁)
    have b := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ Q ^ 2 * L ^ 2 * A₀)
    have c := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ Q ^ 6 * A₂)
    have : Q ^ 2 * ((L * δ) ^ 2 * A₀) = Q ^ 2 * L ^ 2 * A₀ * δ ^ 2 := by ring
    rw [this]
    linarith
  have g3 : T * (T * (3 * ((Q ^ 2 / κ * M) ^ 2 * (δ⁻¹ ^ 2 * A₁) + Q ^ 2 * ((L * δ) ^ 2 * A₀) + (Q ^ 3 / κ) ^ 2 * (δ⁻¹ ^ 4 * A₂)))) ≤ 3 * T ^ 2 * (Q ^ 4 * M ^ 2 * A₁ + Q ^ 2 * L ^ 2 * A₀ + Q ^ 6 * A₂) * y := by
    calc _ = 3 * T ^ 2 * ((Q ^ 2 / κ * M) ^ 2 * (δ⁻¹ ^ 2 * A₁) + Q ^ 2 * ((L * δ) ^ 2 * A₀) + (Q ^ 3 / κ) ^ 2 * (δ⁻¹ ^ 4 * A₂)) := by ring
      _ ≤ 3 * T ^ 2 * ((Q ^ 4 * M ^ 2 * A₁ + Q ^ 2 * L ^ 2 * A₀ + Q ^ 6 * A₂) * y) := mul_le_mul_of_nonneg_left g2 (by positivity)
      _ = _ := by ring
  calc _ ≤ N * (2 * Q ^ 2 * A₁ * y + 2 * Real.exp 1 * (2 * Q ^ 2 * A₁ * y + 3 * T ^ 2 * (Q ^ 4 * M ^ 2 * A₁ + Q ^ 2 * L ^ 2 * A₀ + Q ^ 6 * A₂) * y)) := mul_le_mul_of_nonneg_left (add_le_add g1 (mul_le_mul_of_nonneg_left (add_le_add g1 g3) (by positivity))) N0
    _ = _ := by ring

variable [CompleteSpace W]

/-- **What Schrödinger's equation gives in one black hole.** For each unit `q` and each path there is a life that begins with a given state `x`. It keeps its length. -/
theorem life {h h₁ h₂ : ℝ → ℝ → W →L[ℂ] W} (wi : Timeinside.Within h h₁ h₂) {q n : ℝ} (q0 : q ≠ 0) (n0 : 0 < n) (x : W) :
    ∃ v : ℝ → W, v 0 = x ∧ (∀ s, 0 ≤ s → HasDerivAt v (-(Complex.I • q • h s (n + q ^ 2 * s) (v s))) s) ∧ ∀ s, ‖v s‖ = ‖x‖ := by
  obtain ⟨φ, -, -, -, -, start, law, len⟩ := courses wi n0 q0 (ξ := fun _ => x) (ξ₁ := fun _ => 0) (ξ₂ := fun _ => 0) continuous_const (fun c => hasDerivAt_const c x) fun c => hasDerivAt_const c 0
  refine ⟨fun s => φ s (n + q ^ 2 * s), ?_, fun s s0 => law n s ?_, fun s => len n s⟩
  · show φ 0 (n + q ^ 2 * 0) = x
    rw [mul_zero, add_zero, start]
  · have : 0 ≤ q ^ 2 * s := by positivity
    linarith

/-- **Every state without time inside of a black hole, asked only for the sizes of space.** The content is any one behind the horizon (`Within`). The state `Ψ` is any solution of the equation without time, and nothing is asked of its edges.

The question at the size `t` of the sphere: where is `c`, and what is the momentum that belongs to `c`, as sharp as a window of the width `δ` allows. The answer `(k, n)` names a black hole with the unit `q = unitOf κ δ k` and the path `c = n + q ^ 2 * s`. All answers with `|q| ≤ Q` are allowed. The content is left in the state `left`.

There is a bound `b` for each answer. For every answer, the state that is left at the size `t` is the one that Schrödinger's equation makes, in this black hole, from the state that is left by the same answer at the first size. The square of the error is at most `b`. If the errors of all answers are added up, with the chances of the answers, this is at most `C N (δ ^ 2 + 1 / (κ δ ^ 2) ^ 2)`, where `N` is the largest weight of the state at one size of the sphere. `C` depends neither on `κ` and `δ` nor on the state. With `δ` as the third root of `1 / κ` the sum goes to zero if `κ` grows. -/
theorem every_answer {h h₁ h₂ : ℝ → ℝ → W →L[ℂ] W} (wi : Timeinside.Within h h₁ h₂) {T c₀ c₁ n₀ n₁ Q : ℝ} (T0 : 0 < T) (c0 : 0 < c₀) (near : c₀ < n₀) (n01 : n₀ ≤ n₁) (far : n₁ + Q ^ 2 * T < c₁) {w w₁ w₂ : ℝ → ℝ} (W1 : Window 1 w w₁ w₂) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∀ κ δ, 0 < κ → 0 < δ → δ ≤ δ₀ → ∀ Ψ G : ℝ → ℝ → W, Timeless κ h T c₀ c₁ Ψ G → ∀ N, (∀ s ∈ Icc 0 T, ∫ c in c₀..c₁, ‖Ψ s c‖ ^ 2 ≤ N) →
      ∀ t ∈ Icc 0 T, ∀ K : Finset ℤ, (∀ k ∈ K, k ≠ 0 ∧ |unitOf κ δ k| ≤ Q) → ∃ b : ℤ → ℝ → ℝ, (∀ k, Continuous (b k)) ∧
        (∀ k ∈ K, ∀ n ∈ Icc n₀ n₁, ∀ v : ℝ → W, v 0 = left κ (unitOf κ δ k) c₀ c₁ (sight w δ) n 0 (Ψ 0) →
          (∀ s ∈ Icc 0 T, HasDerivAt v (-(Complex.I • unitOf κ δ k • h s (n + unitOf κ δ k ^ 2 * s) (v s))) s) →
          ‖left κ (unitOf κ δ k) c₀ c₁ (sight w δ) n t (Ψ t) - v t‖ ^ 2 ≤ b k n) ∧
        1 / (4 * δ) * ∑ k ∈ K, ∫ n in n₀..n₁, b k n ≤ C * N * (δ ^ 2 + 1 / (κ * δ ^ 2) ^ 2) := by
  have QT : 0 ≤ Q ^ 2 * T := by positivity
  have c01 : c₀ ≤ c₁ := by linarith
  obtain ⟨a, a₁, -, d, -⟩ := wi.content c0
  have com : IsCompact (Icc 0 T ×ˢ Icc c₀ c₁) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := com.exists_bound_of_continuousOn a.continuousOn
  obtain ⟨L, hL⟩ := com.exists_bound_of_continuousOn a₁.continuousOn
  have mem : ((0 : ℝ), c₀) ∈ Icc 0 T ×ˢ Icc c₀ c₁ := ⟨left_mem_Icc.mpr T0.le, left_mem_Icc.mpr c01⟩
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM _ mem)
  have L0 : 0 ≤ L := (norm_nonneg _).trans (hL _ mem)
  have A0 : ∀ f : ℝ → ℝ, 0 ≤ ∫ u in (-1 : ℝ)..1, f u ^ 2 := fun f => intervalIntegral.integral_nonneg (by norm_num) fun u _ => sq_nonneg _
  refine ⟨2 * Q ^ 2 * (∫ u in (-1 : ℝ)..1, w₁ u ^ 2) + 2 * Real.exp 1 * (2 * Q ^ 2 * (∫ u in (-1 : ℝ)..1, w₁ u ^ 2) + 3 * T ^ 2 * (Q ^ 4 * M ^ 2 * (∫ u in (-1 : ℝ)..1, w₁ u ^ 2) + Q ^ 2 * L ^ 2 * (∫ u in (-1 : ℝ)..1, w u ^ 2) + Q ^ 6 * ∫ u in (-1 : ℝ)..1, w₂ u ^ 2)),
    min 1 (min (n₀ - c₀) (c₁ - (n₁ + Q ^ 2 * T))), ?_, lt_min one_pos (lt_min (by linarith) (by linarith)), fun κ δ κ0 δ0 small Ψ G so N hN t ht K hK => ?_⟩
  · have := A0 w
    have := A0 w₁
    have := A0 w₂
    positivity
  have δ1 : δ ≤ 1 := small.trans (min_le_left _ _)
  have δ2 : δ ≤ n₀ - c₀ := small.trans ((min_le_right _ _).trans (min_le_left _ _))
  have δ3 : δ ≤ c₁ - (n₁ + Q ^ 2 * T) := small.trans ((min_le_right _ _).trans (min_le_right _ _))
  have so' : Timeless κ (fun s c => h s (bend c₀ c)) T c₀ c₁ Ψ G := ⟨so.whole, so.whole', so.along, fun s hs c hc => (so.inward s hs c hc).congr_deriv (by rw [bend_eq hc.1.le])⟩
  have lip : ∀ s ∈ Icc 0 T, ∀ m ∈ Icc c₀ c₁, ∀ c ∈ Icc c₀ c₁, ‖h s (bend c₀ c) - h s (bend c₀ m)‖ ≤ L * |c - m| := fun s hs m hm c hc =>
    (convex_Icc c₀ c₁).norm_image_sub_le_of_norm_hasDerivWithin_le (fun c _ => (d s c).hasDerivWithinAt) (fun c hc => hL (s, c) ⟨hs, hc⟩) hm hc
  have weight : ∀ {f : ℝ → ℝ}, Continuous f → (∀ u, 1 ≤ |u| → f u = 0) → ∀ z a b : ℝ, a ≤ b → ∫ u in a..b, (z * sight f δ u) ^ 2 ≤ z ^ 2 * ∫ u in (-1 : ℝ)..1, f u ^ 2 := fun {f} fc fz z a b ab => by
    simp only [mul_pow]
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (sight_weight fc fz δ0 ab) (sq_nonneg _)
  have key := every_state (Q := Q) (N := N) (t := t) (K := K) (n₀ := n₀) (n₁ := n₁) κ0 δ0 T0 M0 L0 c01 n01 (by linarith) (by linarith) a (fun s _ c _ => wi.self s _ (bend_pos c0 c)) (fun s hs c hc => hM (s, c) ⟨hs, hc⟩) lip (sight_window W1 δ0)
    (Γ := ∫ u in (-1 : ℝ)..1, w u ^ 2) (Γ₁ := δ⁻¹ ^ 2 * ∫ u in (-1 : ℝ)..1, w₁ u ^ 2) (Γ₂ := δ⁻¹ ^ 4 * ∫ u in (-1 : ℝ)..1, w₂ u ^ 2)
    (fun a b ab => sight_weight W1.c W1.zero δ0 ab) (weight W1.c₁ W1.zero₁ _) (fun a b ab => by
      have := weight W1.c₂ W1.zero₂ (δ⁻¹ * δ⁻¹) a b ab
      simp only [mul_assoc] at this ⊢
      refine this.trans (le_of_eq ?_)
      ring) so' hN ht hK
  have N0 : 0 ≤ N := (intervalIntegral.integral_nonneg c01 fun c _ => by positivity).trans (hN 0 (left_mem_Icc.mpr T0.le))
  refine ⟨_, fun k => bill_cont a (sight_window W1 δ0) so.whole k, fun k hk n hn v start law => key.1 k hk n hn v start fun s hs => ?_, key.2.trans (size κ0 δ0 δ1 N0 (A0 w) (A0 w₁) (A0 w₂))⟩
  have e : bend c₀ (n + unitOf κ δ k ^ 2 * s) = n + unitOf κ δ k ^ 2 * s := bend_eq (by
    have : 0 ≤ unitOf κ δ k ^ 2 * s := mul_nonneg (sq_nonneg _) hs.1
    linarith [hn.1])
  exact (law s hs).congr_deriv (by rw [e])

#print axioms inner_part
#print axioms shape
#print axioms sight_window
#print axioms sight_weight
#print axioms size
#print axioms life
#print axioms every_answer
end Askedhole
