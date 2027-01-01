import Chance
import Solved

/- Time from a stretch. Let there be, besides the motion `V s` that the energy operator makes, a second motion `U t` that stretches the first: doing `V s` between `U (-t)` and `U t` is the same as doing `V` for the time `exp (l t) s`. Nothing else is said about the energy operator, what the universe is made of, or how large it is. Then some state never comes back, and so time comes out of almost all questions. -/
namespace Stretched
open Typical Bare Beats Generate Solved Filter
open scoped InnerProductSpace Topology

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- A motion: a group of symmetries of the space of states, with no jumps. -/
structure Motion (V : ℝ → J →ₗᵢ[ℂ] J) : Prop where
  none : ∀ x, V 0 x = x
  add : ∀ s t x, V (s + t) x = V s (V t x)
  cont : ∀ x, Continuous fun t => V t x

/-- **The motion `U` stretches the motion `V`**, at the rate `l`. -/
structure Stretches (U V : ℝ → J →ₗᵢ[ℂ] J) (l : ℝ) : Prop where
  first : Motion U
  second : Motion V
  rate : l ≠ 0
  stretch : ∀ t s x, U t (V s x) = V (Real.exp (l * t) * s) (U t x)

variable {U V : ℝ → J →ₗᵢ[ℂ] J} {l : ℝ}

theorem Motion.back (m : Motion V) (t : ℝ) (x : J) : V t (V (-t) x) = x := by rw [← m.add, add_neg_cancel, m.none]

theorem Motion.forth (m : Motion V) (t : ℝ) (x : J) : V (-t) (V t x) = x := by rw [← m.add, neg_add_cancel, m.none]

theorem Motion.turn (m : Motion V) (t : ℝ) (x y : J) : ⟪V t x, y⟫_ℂ = ⟪x, V (-t) y⟫_ℂ := by
  conv_lhs => rw [← m.back t y]
  exact (V t).inner_map_map _ _

theorem Motion.mirror (m : Motion V) (t : ℝ) (x : J) : ‖V |t| x - x‖ = ‖V t x - x‖ := by
  rcases abs_cases t with ⟨a, _⟩ | ⟨a, _⟩
  · rw [a]
  · rw [a, ← (V t).norm_map, map_sub, m.back, norm_sub_rev]

/-- What the motion takes from `t` close to zero is small. -/
theorem Motion.start (m : Motion V) (x : J) : Tendsto (fun t => V t x) (𝓝 0) (𝓝 x) := by
  have := (m.cont x).tendsto 0
  rwa [m.none] at this

/-- **Two times that are nearly the same, compared by their ratio.** The products after the time `s` and after the time `exp (l t) s` are nearly the same when `t` is small, and this does not depend on `s`. -/
theorem slide (h : Stretches U V l) (t s : ℝ) (x y : J) : ‖⟪V (Real.exp (l * t) * s) x, y⟫_ℂ - ⟪V s x, y⟫_ℂ‖ ≤ ‖U (-t) x - x‖ * ‖y‖ + ‖x‖ * ‖U (-t) y - y‖ := by
  have e : ⟪V (Real.exp (l * t) * s) x, y⟫_ℂ = ⟪V s (U (-t) x), U (-t) y⟫_ℂ := by
    rw [← h.first.turn, h.stretch, h.first.back]
  have d : ⟪V (Real.exp (l * t) * s) x, y⟫_ℂ - ⟪V s x, y⟫_ℂ = ⟪V s (U (-t) x - x), U (-t) y⟫_ℂ + ⟪V s x, U (-t) y - y⟫_ℂ := by
    rw [e, map_sub, inner_sub_left, inner_sub_right]; ring
  rw [d]
  refine (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans (le_of_eq ?_)) ((norm_inner_le_norm _ _).trans (le_of_eq ?_)))
  · rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
  · rw [LinearIsometry.norm_map]

/-- **What changes fades.** Take the difference between a state and what it was. After a long time its product with every state is as small as one likes. -/
theorem fades (h : Stretches U V l) (a : ℝ) (z y : J) : Tendsto (fun s => ⟪V s (V a z - z), y⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨x, hx⟩ : ∃ x, x = V a z - z := ⟨_, rfl⟩
  rw [← hx]
  rw [Metric.tendsto_atTop']
  intro ε ε0
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖z‖ * ‖y‖ / (ε / 2))
  have N0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  -- For small `t` the two times cannot be told apart.
  have small : ∀ᶠ t in 𝓝 (0 : ℝ), ‖U (-t) x - x‖ * ‖y‖ + ‖x‖ * ‖U (-t) y - y‖ < ε / 2 := by
    have n : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg (G := ℝ)).tendsto 0
    have c : ∀ w, Tendsto (fun t => ‖U (-t) w - w‖) (𝓝 0) (𝓝 0) := fun w => tendsto_iff_norm_sub_tendsto_zero.mp ((h.first.start w).comp n)
    have := ((c x).mul_const ‖y‖).add ((c y).const_mul ‖x‖)
    rw [zero_mul, mul_zero, add_zero] at this
    exact this.eventually_lt_const (by linarith)
  -- The times `s`, `s + a`, ..., `s + N a` are nearly the same in this sense, when `s` is large.
  have near : ∀ k : ℕ, ∀ᶠ s in atTop, ‖⟪V (s + k * a) x, y⟫_ℂ - ⟪V s x, y⟫_ℂ‖ < ε / 2 := fun k => by
    have r : Tendsto (fun s : ℝ => 1 + k * a / s) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x := k * a)).div_atTop tendsto_id |>.const_add 1
    have t : Tendsto (fun s : ℝ => Real.log (1 + k * a / s) / l) atTop (𝓝 0) := by
      have := ((Real.continuousAt_log one_ne_zero).tendsto.comp r).div_const l
      simpa using this
    filter_upwards [t.eventually small, r.eventually_const_lt zero_lt_one, eventually_gt_atTop 0] with s h₁ h₂ s0
    have e : s + k * a = Real.exp (l * (Real.log (1 + k * a / s) / l)) * s := by
      rw [mul_div_cancel₀ _ h.rate, Real.exp_log h₂]; field_simp
    rw [e]
    exact (slide h _ s x y).trans_lt h₁
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((Finset.range N).eventually_all.mpr fun k _ => near k)
  refine ⟨T, fun s hs => ?_⟩
  have near := hT s hs.le
  rw [dist_zero_right]
  -- But the sum over all these times has only two ends.
  have ends : ∑ k ∈ Finset.range N, ⟪V (s + k * a) x, y⟫_ℂ = ⟪V (s + N * a) z - V s z, y⟫_ℂ := by
    have one : ∀ k : ℕ, V (s + k * a) x = V (s + ((k + 1 : ℕ) : ℝ) * a) z - V (s + (k : ℝ) * a) z := fun k => by
      rw [hx, map_sub, ← h.second.add]; congr 3; push_cast; ring
    rw [← sum_inner, Finset.sum_congr rfl fun k _ => one k, Finset.sum_range_sub (fun k : ℕ => V (s + (k : ℝ) * a) z)]
    simp
  have all : (N : ℂ) * ⟪V s x, y⟫_ℂ = ⟪V (s + N * a) z - V s z, y⟫_ℂ - ∑ k ∈ Finset.range N, (⟪V (s + k * a) x, y⟫_ℂ - ⟪V s x, y⟫_ℂ) := by
    rw [Finset.sum_sub_distrib, ends, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have b₁ : ‖⟪V (s + N * a) z - V s z, y⟫_ℂ‖ ≤ 2 * ‖z‖ * ‖y‖ := (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by rw [LinearIsometry.norm_map, LinearIsometry.norm_map]; linarith)) (norm_nonneg _))
  have b₂ : ‖∑ k ∈ Finset.range N, (⟪V (s + k * a) x, y⟫_ℂ - ⟪V s x, y⟫_ℂ)‖ ≤ N * (ε / 2) := by
    refine (norm_sum_le_of_le _ fun k hk => (near k hk).le).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have b₃ : N * ‖⟪V s x, y⟫_ℂ‖ ≤ 2 * ‖z‖ * ‖y‖ + N * (ε / 2) := by
    have : ‖(N : ℂ) * ⟪V s x, y⟫_ℂ‖ = N * ‖⟪V s x, y⟫_ℂ‖ := by rw [norm_mul, Complex.norm_natCast]
    rw [← this, all]
    exact (norm_sub_le _ _).trans (add_le_add b₁ b₂)
  rw [div_lt_iff₀ (by linarith)] at hN
  by_contra q
  have := mul_le_mul_of_nonneg_left (not_lt.mp q) N0.le
  linarith

/-- The same for the motion that stretches. This is simpler, and it is known from the theory of flows. -/
theorem fades' (h : Stretches U V l) (a : ℝ) (z y : J) : Tendsto (fun t => ⟪U (-(t / l)) (V a z - z), y⟫_ℂ) atTop (𝓝 0) := by
  have e : ∀ t, ⟪U (-(t / l)) (V a z - z), y⟫_ℂ = ⟪U (-(t / l)) z, V (-(Real.exp (-t) * a)) y - y⟫_ℂ := fun t => by
    rw [map_sub, h.stretch, show l * -(t / l) = -t by field_simp [h.rate], inner_sub_left, inner_sub_right, h.second.turn]
  simp only [e]
  have c : Tendsto (fun t => -(Real.exp (-t) * a)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero).mul_const a).neg
  have := (tendsto_iff_norm_sub_tendsto_zero.mp ((h.second.start y).comp c)).const_mul ‖z‖
  rw [mul_zero] at this
  refine squeeze_zero_norm (fun t => (norm_inner_le_norm _ _).trans (le_of_eq ?_)) this
  rw [LinearIsometry.norm_map]; rfl

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] {ι : D →ₗᵢ[ℂ] J}

/-- A state whose product with itself fades never comes back. -/
theorem gone (m : Motion V) {x : D} (x0 : x ≠ 0) (f : Tendsto (fun s => ⟪V s (ι x), ι x⟫_ℂ) atTop (𝓝 0)) : Away V ι x := fun s inf back => by
  have b := tendsto_iff_norm_sub_tendsto_zero.mp (AllOrNone.mem.mp back)
  have b' : Tendsto (fun n => V |s n| (ι x)) atTop (𝓝 (ι x)) := tendsto_iff_norm_sub_tendsto_zero.mpr (b.congr fun n => (m.mirror _ _).symm)
  have u := tendsto_nhds_unique (b'.inner tendsto_const_nhds) (f.comp inf)
  rw [inner_self_eq_zero] at u
  exact x0 (ι.injective (by rw [u, map_zero]))

/-- **A state that is made by a change never comes back.** -/
theorem away (h : Stretches U V l) {x : D} (x0 : x ≠ 0) {a : ℝ} {z : J} (e : ι x = V a z - z) : Away V ι x :=
  gone h.second x0 (by rw [e]; exact fades h a z _)

/-- The states that a motion does not change. -/
def still (V : ℝ → J →ₗᵢ[ℂ] J) : Submodule ℂ J where
  carrier := {u | ∀ t, V t u = u}
  zero_mem' t := map_zero _
  add_mem' a b t := by rw [map_add, a t, b t]
  smul_mem' z _ a t := by rw [map_smul, a t]

/-- The states whose products with all others fade. -/
def fading (W : ℝ → J →ₗᵢ[ℂ] J) : Submodule ℂ J where
  carrier := {x | ∀ y, Tendsto (fun s => ⟪W s x, y⟫_ℂ) atTop (𝓝 0)}
  zero_mem' y := by simp
  add_mem' a b y := by simpa only [map_add, inner_add_left, add_zero] using (a y).add (b y)
  smul_mem' z x a y := by simpa only [map_smul, inner_smul_left, mul_zero] using (a y).const_mul ((starRingEnd ℂ) z)

theorem fading_closed (W : ℝ → J →ₗᵢ[ℂ] J) : IsClosed (fading W : Set J) := by
  refine isClosed_of_closure_subset fun x hx y => ?_
  rw [Metric.tendsto_atTop']
  intro ε ε0
  obtain ⟨z, hz, d⟩ := Metric.mem_closure_iff.mp hx (ε / (2 * (‖y‖ + 1))) (by positivity)
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop'.mp (hz y) (ε / 2) (by linarith)
  refine ⟨T, fun s hs => ?_⟩
  have a := hT s hs
  rw [dist_zero_right] at a ⊢
  have e : ⟪W s x, y⟫_ℂ = ⟪W s (x - z), y⟫_ℂ + ⟪W s z, y⟫_ℂ := by rw [map_sub, inner_sub_left]; ring
  have b : ‖⟪W s (x - z), y⟫_ℂ‖ ≤ ε / 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [LinearIsometry.norm_map, ← dist_eq_norm]
    calc dist x z * ‖y‖ ≤ ε / (2 * (‖y‖ + 1)) * (‖y‖ + 1) := mul_le_mul d.le (by linarith) (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  rw [e]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **A stretch and fixed levels of energy exclude each other.** If there is a stretch, no state has a sharp energy but zero. So a universe with separate levels, such as one that grows and falls back with the clocks that go along with it, has no such stretch. -/
theorem no_levels (h : Stretches U V l) {x : J} {E : ℝ} (E0 : E ≠ 0) (sharp : ∀ t, V t x = Complex.exp (-(Complex.I * E * t)) • x) : x = 0 := by
  have e : V (Real.pi / E) x - x = (-2 : ℂ) • x := by
    rw [sharp, show -(Complex.I * E * ((Real.pi / E : ℝ) : ℂ)) = -(Real.pi * Complex.I) by push_cast; field_simp [Complex.ofReal_ne_zero.mpr E0], Complex.exp_neg, Complex.exp_pi_mul_I]; module
  have f := (fades h (Real.pi / E) x x).norm
  rw [e, norm_zero] at f
  have c : ∀ s, ‖⟪V s ((-2 : ℂ) • x), x⟫_ℂ‖ = 2 * ‖x‖ ^ 2 := fun s => by
    have n : ‖Complex.exp (-(Complex.I * E * s))‖ = 1 := by
      rw [show -(Complex.I * E * s) = ((-(E * s) : ℝ) : ℂ) * Complex.I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
    rw [map_smul, sharp, inner_smul_left, inner_smul_left, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, n, inner_self_eq_norm_sq_to_K]
    simp
  simp only [c] at f
  have := tendsto_nhds_unique f tendsto_const_nhds
  have : ‖x‖ ^ 2 = 0 := by linarith
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

variable [CompleteSpace J]

/-- The mean of a state over a short time is close to it. -/
theorem Motion.mean (m : Motion V) (x : J) {ε : ℝ} (ε0 : 0 < ε) : ∃ r : ℝ, dist x (((r⁻¹ : ℝ) : ℂ) • total V m.cont r x) < ε := by
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.mp ((tendsto_iff_norm_sub_tendsto_zero.mp (m.start x)).eventually_lt_const (half_pos ε0))
  obtain ⟨r, hr⟩ : ∃ r, r = δ / 2 := ⟨_, rfl⟩
  have r0 : 0 < r := by linarith
  refine ⟨r, ?_⟩
  have e : total V m.cont r x - r • x = ∫ t in (0 : ℝ)..r, (V t x - x) := by
    rw [intervalIntegral.integral_sub ((m.cont _).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero, total_at]
  have b : ‖total V m.cont r x - r • x‖ ≤ ε / 2 * r := by
    rw [e]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := r) (f := fun t => V t x - x) (C := ε / 2) fun t ht => by
      rw [Set.uIoc_of_le r0.le] at ht
      exact (hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2])).le
    rwa [sub_zero, abs_of_pos r0] at this
  have s : ((r⁻¹ : ℝ) : ℂ) • total V m.cont r x - x = ((r⁻¹ : ℝ) : ℂ) • (total V m.cont r x - r • x) := by
    rw [smul_sub, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ r0.ne', Complex.ofReal_one, one_smul]
  rw [dist_comm, dist_eq_norm, s, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr r0)]
  have := mul_le_mul_of_nonneg_left b (inv_pos.mpr r0).le
  rw [mul_comm (ε / 2), inv_mul_cancel_left₀ r0.ne'] at this
  linarith

/-- The energy operator is defined on states close to every state. -/
theorem Motion.all (m : Motion V) : DenseRange (ins V) := fun x => Metric.mem_closure_iff.mpr fun _ ε0 => by
  obtain ⟨r, hr⟩ := m.mean x ε0
  exact ⟨_, ⟨((r⁻¹ : ℝ) : ℂ) • ⟨_, smooth m.add m.cont r x⟩, rfl⟩, hr⟩

/-- What a motion can change is all that is at right angles to the states that it does not change. -/
theorem changed (m : Motion V) {F : Submodule ℂ J} (cl : IsClosed (F : Set J)) (all : ∀ a z, V a z - z ∈ F) : (still V)ᗮ ≤ F := by
  have : CompleteSpace F := cl.completeSpace_coe
  rw [← F.orthogonal_orthogonal]
  refine Submodule.orthogonal_le fun w hw t => ?_
  refine ext_inner_right ℂ fun z => ?_
  have := (F.mem_orthogonal' w).mp hw _ (all (-t) z)
  rw [inner_sub_right, sub_eq_zero] at this
  rw [m.turn, this]

/-- **Every state fades** that has no part that stays the same, for every energy operator that is stretched. -/
theorem every (h : Stretches U V l) : (still V)ᗮ ≤ fading V := changed h.second (fading_closed V) fun a z y => fades h a z y

theorem every' (h : Stretches U V l) : (still V)ᗮ ≤ fading fun t => U (-(t / l)) := changed h.second (fading_closed _) fun a z y => fades' h a z y

/-- **Every state never comes back** that has no part that stays the same. -/
theorem never (h : Stretches U V l) {x : D} (x0 : x ≠ 0) (hx : ι x ∈ (still V)ᗮ) : Away V ι x := gone h.second x0 (every h hx _)

/-- The same for the motion that stretches. What does not come back are the states with no part that the other motion leaves the same. -/
theorem never' (h : Stretches U V l) {x : D} (x0 : x ≠ 0) (hx : ι x ∈ (still V)ᗮ) : Away U ι x := by
  have f := every' h hx (ι x)
  rcases lt_or_gt_of_ne h.rate with q | q
  · refine gone h.first x0 ((f.comp (tendsto_id.const_mul_atTop (neg_pos.mpr q))).congr fun t => ?_)
    show ⟪U (-(-l * t / l)) (ι x), ι x⟫_ℂ = _
    rw [show -(-l * t / l) = t by field_simp [h.rate]]
  · refine gone h.first x0 ?_
    have := (f.comp (tendsto_id.const_mul_atTop q)).star
    rw [star_zero] at this
    refine this.congr fun t => ?_
    show (starRingEnd ℂ) ⟪U (-(l * t / l)) (ι x), ι x⟫_ℂ = _
    rw [inner_conj_symm, mul_div_cancel_left₀ _ h.rate, h.first.turn]

/-- If the motion changes some state, it changes one on which the energy operator is defined. -/
theorem Motion.moved (m : Motion V) (moves : ∃ a z, V a z ≠ z) : ∃ (a : ℝ) (z : Dom V), move V m.add a z - z ≠ 0 := by
  obtain ⟨a, z, hz⟩ := moves
  by_contra n
  push_neg at n
  refine hz (m.all.induction_on (p := fun z => V a z = z) z (isClosed_eq (V a).continuous continuous_id) fun z => ?_)
  exact sub_eq_zero.mp (congrArg Subtype.val (n a z))

/-- **There are states on which the energy operator is as small as one likes.** The stretch makes them out of any state. -/
theorem null (h : Stretches U V l) (some : ∃ x : J, x ≠ 0) {ε : ℝ} (ε0 : 0 < ε) : ∃ x : Dom V, ‖x‖ = 1 ∧ ‖gen V x‖ ≤ ε := by
  obtain ⟨z, z0⟩ : ∃ z : Dom V, z ≠ 0 := by
    obtain ⟨x, x0⟩ := some
    by_contra n
    push_neg at n
    exact x0 (h.second.all.induction_on (p := fun x => x = 0) x (isClosed_eq continuous_id continuous_const) fun z => by rw [n z, map_zero])
  have N0 : 0 < ‖z‖ := norm_pos_iff.mpr z0
  obtain ⟨u, hu⟩ : ∃ u : Dom V, u = ((‖z‖⁻¹ : ℝ) : ℂ) • z := ⟨_, rfl⟩
  have u1 : ‖u‖ = 1 := by rw [hu, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr N0), inv_mul_cancel₀ N0.ne']
  -- The time by which the energy gets small enough.
  obtain ⟨c, c0, hc⟩ : ∃ c : ℝ, 0 < c ∧ c * ‖gen V u‖ ≤ ε := ⟨ε / (‖gen V u‖ + 1), by positivity, by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg (gen V u)]⟩
  obtain ⟨t, ht⟩ : ∃ t, t = -(Real.log c / l) := ⟨_, rfl⟩
  have e : Real.exp (l * t) * c = 1 := by
    rw [ht, show l * -(Real.log c / l) = -Real.log c by field_simp [h.rate], Real.exp_neg, Real.exp_log c0, inv_mul_cancel₀ c0.ne']
  have m : ∀ s, V s (U t (u : J)) = U t (V (c * s) (u : J)) := fun s => by rw [h.stretch, ← mul_assoc, e, one_mul]
  have d : HasDerivAt (fun s => V s (U t (u : J))) (-Complex.I • ((c : ℂ) • U t (gen V u))) 0 := by
    have a : HasDerivAt (fun s : ℝ => c * s) c 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
    have b : HasDerivAt (fun s => V s (u : J)) (-Complex.I • gen V u) (c * 0) := by rw [mul_zero]; exact hasDerivAt_gen u
    have := ((U t).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (b.scomp (0 : ℝ) a)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => m s)
    show U t (c • -Complex.I • gen V u) = _
    rw [← Complex.coe_smul, map_smul, map_smul, smul_comm]
  obtain ⟨hx, g⟩ := gen_eq d
  refine ⟨⟨U t (u : J), hx⟩, ((U t).norm_map _).trans u1, ?_⟩
  rw [g, norm_smul, LinearIsometry.norm_map, Complex.norm_real, Real.norm_eq_abs, abs_of_pos c0]
  exact hc

/-- What the theorem says about a motion: in each state that never changes, take any finite number of questions, each with two or more "yes" states, and add any amount of some fixed questions to them. For all amounts but countably many each of the sums tells time and law, for ever, and any two of them tell the same time. -/
def Clocks (V : ℝ → J →ₗᵢ[ℂ] J) (m : Motion V) : Prop :=
  ∀ ψ : Dom V →ₗ[ℂ] ℂ, ψ ≠ 0 → (∀ t x, ψ (move V m.add t x) = ψ x) → ∀ (S : Type) [Fintype S] (k : S → ℕ),
    Chance.Sure {q : ∀ s, Fin (k s + 2) → Dom V | (∀ s, Tells V (ins V) ψ (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime V (ins V) (q s) (q s')}

theorem Motion.clocks (m : Motion V) {x : Dom V} (hx : Away V (ins V) x) : Clocks V m := fun _ ψ0 still _ _ k =>
  Chance.many (world m.none m.add m.cont still) m.all (fine m.none m.add m.all ψ0 still) hx k

/-- **Time from a stretch.** Let a motion `U` stretch the motion `V` that the energy operator makes, and let `V` change at least one state. Then there are states `ψ` of the universe that never change, and in each of them time comes out of almost all questions, for ever, and it is one time. -/
theorem time (h : Stretches U V l) (moves : ∃ a z, V a z ≠ z) : (∃ ψ : Dom V →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ ∀ t x, ψ (move V h.second.add t x) = ψ x) ∧ Clocks V h.second := by
  refine ⟨unchanging h.second.none h.second.add h.second.cont fun _ ε0 => null h ?_ ε0, ?_⟩
  · obtain ⟨a, z, hz⟩ := moves
    exact ⟨z, fun e => hz (by rw [e, map_zero])⟩
  · obtain ⟨a, z, hz⟩ := h.second.moved moves
    exact h.second.clocks (away h hz (ι := ins V) (a := a) (z := z) rfl)

/-- **The same when the motion that stretches is the one of time**, in each state that it does not change. So it is at every horizon: the time of those who stay outside stretches the shifts along the horizon. -/
theorem time' (h : Stretches U V l) (moves : ∃ a z, V a z ≠ z) : Clocks U h.first := by
  obtain ⟨a, z, hz⟩ := moves
  have w : V a z - z ∈ (still V)ᗮ := ((still V).mem_orthogonal _).mpr fun u hu => by
    rw [inner_sub_right, sub_eq_zero]
    conv_lhs => rw [← hu a]
    exact (V a).inner_map_map _ _
  have w0 : V a z - z ≠ 0 := sub_ne_zero.mpr hz
  -- The other motion keeps the states that `V` does not change.
  have keep : ∀ t u, u ∈ still V → U t u ∈ still V := fun t u hu s => by
    have := h.stretch t (Real.exp (-(l * t)) * s) u
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, hu] at this
    exact this.symm
  obtain ⟨r, hr⟩ := h.first.mean (V a z - z) (norm_pos_iff.mpr w0)
  have T0 : total U h.first.cont r (V a z - z) ≠ 0 := fun e => by rw [e, smul_zero, dist_zero_right] at hr; exact lt_irrefl _ hr
  refine h.first.clocks (x := ⟨_, smooth h.first.add h.first.cont r (V a z - z)⟩) (never' h (fun e => T0 (congrArg Subtype.val e)) ?_)
  show total U h.first.cont r (V a z - z) ∈ (still V)ᗮ
  rw [Submodule.mem_orthogonal]
  intro u hu
  have c := (innerSL ℂ u).intervalIntegral_comp_comm ((h.first.cont (V a z - z)).intervalIntegrable (μ := MeasureTheory.volume) 0 r)
  rw [total_at]
  refine c.symm.trans ((intervalIntegral.integral_congr fun t _ => ?_).trans intervalIntegral.integral_zero)
  show ⟪u, U t (V a z - z)⟫_ℂ = 0
  have := h.first.turn (-t) u (V a z - z)
  rw [neg_neg] at this
  rw [← this]
  exact ((still V).mem_orthogonal _).mp w _ (keep _ _ hu)

#print axioms fades
#print axioms fades'
#print axioms null
#print axioms no_levels
#print axioms never
#print axioms never'
#print axioms time
#print axioms time'
end Stretched
