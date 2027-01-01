import Flight

/- A universe with a beginning. Near the volume zero, curvature and masses fade away. So some state flies off freely, and never comes back, whatever the energy operator does elsewhere. -/
namespace Origin
open Kasner MeasureTheory Filter Metric Typical Bare Beats Flight
open scoped Topology InnerProductSpace ComplexConjugate ContDiff

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A hill with a smooth edge. -/
noncomputable def cube (s : ℝ) : ℝ := max 0 s ^ 3

theorem cube_smooth : ContDiff ℝ 2 cube := by
  have pow : ∀ n : ℕ, ∀ s : ℝ, HasDerivAt (fun s : ℝ => max 0 s ^ (n + 2)) ((n + 2 : ℕ) * max 0 s ^ (n + 1)) s := fun n s => by
    rcases lt_trichotomy s 0 with h | h | h
    · have e : (fun s : ℝ => max 0 s ^ (n + 2)) =ᶠ[𝓝 s] fun _ => 0 := by filter_upwards [Iio_mem_nhds h] with r hr; rw [max_eq_left (le_of_lt hr), zero_pow (by omega)]
      rw [max_eq_left h.le, zero_pow (by omega), mul_zero]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq e
    · subst h
      rw [max_self, zero_pow (by omega), mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
      simp only [zero_add, max_self, smul_zero, sub_zero]
      rw [zero_pow (by omega)]
      simp only [sub_zero]
      refine Asymptotics.IsBigO.trans_isLittleO (g := fun s : ℝ => s ^ (n + 2)) (Asymptotics.isBigO_of_le _ fun s => ?_) (by simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := n + 2) (by omega))
      rw [norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (le_abs_self _)
    · have e : (fun s : ℝ => max 0 s ^ (n + 2)) =ᶠ[𝓝 s] fun s => s ^ (n + 2) := by filter_upwards [Ioi_mem_nhds h] with r hr; rw [max_eq_right (le_of_lt hr)]
      rw [max_eq_right h.le]
      exact (hasDerivAt_pow (n + 2) s).congr_of_eventuallyEq e
  have d₁ : deriv cube = fun s => 3 * max 0 s ^ 2 := funext fun s => by have := (pow 1 s).deriv; norm_num at this; exact this
  have d₂ : deriv (fun s : ℝ => 3 * max 0 s ^ 2) = fun s => 6 * max 0 s := funext fun s => by
    refine ((pow 0 s).const_mul 3).deriv.trans ?_
    norm_num; ring
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun s => (pow 1 s).differentiableAt, by simp, ?_⟩
  rw [d₁, show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun s => ((pow 0 s).const_mul 3).differentiableAt, by simp, ?_⟩
  rw [d₂, contDiff_zero]; fun_prop

omit [DecidableEq I] in
/-- A smooth state that is not zero, near a given place. -/
theorem bump (p : I → ℝ) {ρ : ℝ} (ρ0 : 0 < ρ) : ∃ f : State (volume : Measure (I → ℝ)), ContDiff ℝ 2 f ∧ f ≠ 0 ∧ ∀ x, f x ≠ 0 → dist x p < ρ := by
  let g : (I → ℝ) → ℝ := fun x => ∏ i, cube (ρ ^ 2 - (x i - p i) ^ 2)
  have gs : ContDiff ℝ 2 g := contDiff_prod fun i _ => cube_smooth.comp (contDiff_const.sub (((contDiff_apply ℝ ℝ i).sub contDiff_const).pow 2))
  have out : ∀ x, g x ≠ 0 → dist x p < ρ := fun x hx => by
    rw [dist_pi_lt_iff ρ0]
    intro i
    have := Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i)
    rw [Real.dist_eq]
    by_contra h
    push_neg at h
    refine this ?_
    unfold cube
    rw [max_eq_left (by nlinarith [sq_abs (x i - p i)]), zero_pow (by norm_num)]
  refine ⟨⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp gs.continuous, HasCompactSupport.intro (isCompact_closedBall p ρ) fun x hx => ?_⟩, Complex.ofRealCLM.contDiff.comp gs, fun h => ?_, fun x hx => out x fun h => hx (by show (g x : ℂ) = 0; rw [h, Complex.ofReal_zero])⟩
  · by_contra h
    exact hx (mem_closedBall.mpr (out x fun q => h (by rw [q, Complex.ofReal_zero])).le)
  · have : (g p : ℂ) = 0 := congrArg (fun y : State (volume : Measure (I → ℝ)) => y p) h
    rw [Complex.ofReal_eq_zero] at this
    refine absurd this (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    unfold cube
    rw [sub_self, max_eq_right (by nlinarith)]
    exact pow_ne_zero _ (by nlinarith)

variable {J D : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ}

/-- **Everything else fades away** in the directions `O`. A state `f` of the quantities `x i`, joined with some fixed state of all the rest, is the state `j f` of the universe. For smooth `f` that live in the directions `O` at the distance `t`, the energy operator is the sum of the squares of the momenta, up to at most `K / t ^ 2`. -/
def Fades (ι : D →ₗᵢ[ℂ] J) (H : D →ₗ[ℂ] J) (j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J) (c : I → ℝ) (O : Set (I → ℝ)) (T K : ℝ) : Prop :=
  ∀ t, T ≤ t → ∀ f g : State (volume : Measure (I → ℝ)), ContDiff ℝ 2 f → (∀ x, f x ≠ 0 → t⁻¹ • x ∈ O) → (∀ x, g x = kin c f x) → ∃ d : D, ι d = j f ∧ ‖H d - j g‖ ≤ K / t ^ 2 * ‖f‖

/-- **Some state never comes back**, if there are directions in which everything else fades away. -/
theorem away (w : World V ι U H ψ) {j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J} {c : I → ℝ} (c0 : ∀ i, c i ≠ 0) {O : Set (I → ℝ)} (oO : IsOpen O) {p : I → ℝ} (hp : p ∈ O) (p0 : p ≠ 0) {T K : ℝ} (K0 : 0 ≤ K) (calm : Fades ι H j c O T K) : ∃ x : D, Away V ι x := by
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp oO p hp
  have P0 : 0 < ‖p‖ := norm_pos_iff.mpr p0
  obtain ⟨f, fs, f0, near⟩ := bump p (lt_min r0 (half_pos P0))
  have fO : ∀ x, f x ≠ 0 → x ∈ O := fun x hx => hr (mem_ball.mpr ((near x hx).trans_le (min_le_left _ _)))
  have lo : ∀ x, f x ≠ 0 → ‖p‖ / 2 < ‖x‖ := fun x hx => by
    have := (near x hx).trans_le (min_le_right _ _)
    rw [dist_eq_norm] at this
    have := norm_sub_norm_le p x
    rw [norm_sub_rev] at this; linarith
  have hi : ∀ x, f x ≠ 0 → ‖x‖ < 3 * ‖p‖ / 2 := fun x hx => by
    have := (near x hx).trans_le (min_le_right _ _)
    rw [dist_eq_norm] at this
    have := norm_sub_norm_le x p; linarith
  have N0 : 0 < ‖f‖ := norm_pos_iff.mpr f0
  -- The error of the whole flight from the time `t₀` on is `B / t₀`.
  let B := ‖moved c f fs‖ + K * ‖f‖
  have B0 : 0 ≤ B := by positivity
  let t₀ := max (max T 0 + 1) (2 * B / ‖f‖)
  have t1 : 1 ≤ t₀ := (by linarith [le_max_right T 0] : (1 : ℝ) ≤ max T 0 + 1).trans (le_max_left _ _)
  have tT : T < t₀ := (by linarith [le_max_left T 0] : T < max T 0 + 1).trans_le (le_max_left _ _)
  have tB : B / t₀ ≤ ‖f‖ / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have := le_max_right (max T 0 + 1) (2 * B / ‖f‖)
    rw [div_le_iff₀ N0] at this
    show B ≤ ‖f‖ / 2 * t₀
    linarith
  have pos : ∀ {t}, max T 0 < t → 0 < t := fun h => (le_max_right _ _).trans_lt h
  have in_t : ∀ t, max T 0 < t → ∀ x, spread c f t x ≠ 0 → f (t⁻¹ • x) ≠ 0 := fun t ht x hx h => hx (by rw [spread_at c f (pos ht)]; unfold wave; rw [h, zero_mul, mul_zero])
  have ch : ∀ t, ∃ d : D, max T 0 < t → ι d = j (spread c f t) ∧ ‖H d - j (moved c (spread c f t) (spread_smooth c fs t))‖ ≤ K / t ^ 2 * ‖spread c f t‖ := fun t => by
    by_cases h : max T 0 < t
    · obtain ⟨d, hd⟩ := calm t ((le_max_left _ _).trans h.le) (spread c f t) (moved c (spread c f t) (spread_smooth c fs t)) (spread_smooth c fs t) (fun x hx => fO _ (in_t t h x hx)) fun _ => rfl
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun q => absurd q h⟩
  choose u hu using ch
  have late : ∀ {t}, t₀ ≤ t → max T 0 < t := fun h => ((by linarith : max T 0 < max T 0 + 1).trans_le (le_max_left _ _)).trans_le h
  -- What the flight still differs from the law is a flying state again.
  let m := moved c f fs
  let e : ℝ → State (volume : Measure (I → ℝ)) := fun t => (Complex.I * (t : ℂ)⁻¹ ^ 2) • spread c m t
  let v : ℝ → State (volume : Measure (I → ℝ)) := fun t => e t - Complex.I • moved c (spread c f t) (spread_smooth c fs t)
  have ev : ∀ t, 0 < t → ∀ x, v t x = rate c f t x := fun t t0 x => by
    show Complex.I * (t : ℂ)⁻¹ ^ 2 * spread c m t x - Complex.I * kin c (spread c f t) x = _
    rw [spread_at c m t0, show (spread c f t : (I → ℝ) → ℂ) = wave c f t from funext (spread_at c f t0), sub_eq_iff_eq_add]
    exact (wave_error c0 fs t0 x).symm
  have d : ∀ t, t₀ ≤ t → HasDerivAt (fun t => ι (u t)) (j (v t)) t := fun t ht => by
    have t0 := pos (late ht)
    have h := Tracks.path (μ := (volume : Measure (I → ℝ))) (F := wave c f) (F' := rate c f) (u := spread c f) (v := v t) (R := 3 * ‖p‖ * t) (r := t / 2) t0 (fun s hs x => spread_at c f hs x) (ev t t0) (fun s hs x => wave_rate c (fs.of_le one_le_two) hs x)
      (rate_cont c (fs.of_le one_le_two)) (half_pos t0) fun s hs x hx => by
        have := abs_lt.mp hs
        have s0 : 0 < s := by linarith
        by_contra q
        have q : f (s⁻¹ • x) ≠ 0 := fun h => q (by unfold wave; rw [h, zero_mul, mul_zero])
        have := hi _ q
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos s0, inv_mul_lt_iff₀ s0] at this
        nlinarith
    refine (j.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h |>.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (late ht)] with s hs
    exact (hu s hs).1
  have err : ∀ t, t₀ ≤ t → ‖j (v t) + Complex.I • H (u t)‖ ≤ B / t ^ 2 := fun t ht => by
    have t0 := pos (late ht)
    have q : j (v t) + Complex.I • H (u t) = j (e t) + Complex.I • (H (u t) - j (moved c (spread c f t) (spread_smooth c fs t))) := by
      show j (e t - Complex.I • _) + _ = _
      rw [map_sub, j.map_smul Complex.I, smul_sub]; abel
    rw [q]
    refine (norm_add_le _ _).trans ?_
    rw [j.norm_map, norm_smul, norm_smul, Complex.norm_I, one_mul, spread_norm c m t0, norm_mul, Complex.norm_I, one_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos t0]
    have := (hu t (late ht)).2
    rw [spread_norm c f t0] at this
    calc _ ≤ t⁻¹ ^ 2 * ‖m‖ + K / t ^ 2 * ‖f‖ := by gcongr
      _ = B / t ^ 2 := by show _ = (‖m‖ + K * ‖f‖) / t ^ 2; field_simp
  have t00 : 0 < t₀ := by linarith
  refine ⟨u t₀, Escapes.away w (T := 4 * t₀) (r := B / t₀) (δ := ‖f‖ / 2) d (b := fun t => B / t₀ - B / t) (b' := fun t => B / t ^ 2) (by simp) (fun t ht => ?_) err (fun t ht => ?_) (half_pos N0) fun t ht => ?_⟩
  · have t0 := pos (late ht)
    refine ((((hasDerivAt_inv t0.ne').const_mul B).const_sub (B / t₀)).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [div_eq_mul_inv])
    field_simp
  · have := div_nonneg B0 (pos (late ht)).le
    show B / t₀ - B / t ≤ B / t₀; linarith
  -- At four times the time the flying state lives somewhere else.
  · have ht' : t₀ ≤ t := by linarith
    have t0 := pos (late ht')
    have a : ‖u t - u t₀‖ = ‖spread c f t - spread c f t₀‖ := by
      rw [← ι.norm_map, map_sub, (hu t (late ht')).1, (hu t₀ (late le_rfl)).1, ← map_sub, j.norm_map]
    have o : ⟪spread c f t, spread c f t₀⟫_ℂ = 0 := by
      rw [inner_eq]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      show conj (spread c f t x) * spread c f t₀ x = 0
      by_contra q
      have h₁ := lo _ (in_t t (late ht') x fun h => q (by rw [h, map_zero, zero_mul]))
      have h₂ := hi _ (in_t t₀ (late le_rfl) x fun h => q (by rw [h, mul_zero]))
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos t0, lt_inv_mul_iff₀ t0] at h₁
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos t00, inv_mul_lt_iff₀ t00] at h₂
      nlinarith
    have s := norm_sub_sq (𝕜 := ℂ) (spread c f t) (spread c f t₀)
    rw [o, spread_norm c f t0, spread_norm c f t00, map_zero, mul_zero, sub_zero] at s
    rw [a]
    have : ‖f‖ ≤ ‖spread c f t - spread c f t₀‖ := (sq_le_sq₀ N0.le (norm_nonneg _)).mp (by rw [s]; nlinarith)
    linarith

/-- **So almost every question tells time and law, for ever**, in every state of this universe that never changes. -/
theorem time (w : World V ι U H ψ) (dense : DenseRange ι) (state : Decided.State ψ) {j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J} {c : I → ℝ} (c0 : ∀ i, c i ≠ 0) {O : Set (I → ℝ)} (oO : IsOpen O) {p : I → ℝ} (hp : p ∈ O) (p0 : p ≠ 0) {T K : ℝ} (K0 : 0 ≤ K)
    (calm : Fades ι H j c O T K) (k : ℕ) : Dense {c : Fin (k + 2) → D | Tells V ι ψ c} := (exactly w dense state).mp (away w c0 oO hp p0 K0 calm) k

#print axioms cube_smooth
#print axioms bump
#print axioms away
#print axioms time
end Origin
