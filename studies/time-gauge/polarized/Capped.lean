import Covariant
import Superposed
import Joined
import Emergent

/- **The rate of a clock along a whole history.** The rate operator is cut off at a highest value `Q`, so that it has one bound for all numbers of rows. For a state with a definite geometry, and for `Q` above all the rates of general relativity in a stretch of time, the operator is then nearly the rate of general relativity not only at each moment but in the mean over the whole stretch. With this the motion with the total energy, waves and clocks together, is under control. -/
namespace Capped
open Swaps Mirror Weave Entries Glide Evolve Faithful Regained Adjoined Paced Applied Offaxis Determinants Corner Clocks Covariant Joined
open Filter Topology Asymptotics MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal

/-- A number, cut off at zero and at `Q`. -/
noncomputable def clip (Q x : ℝ) : ℝ := max 0 (min x Q)

theorem clip_flows (Q : ℝ) : Continuous (clip Q) := by unfold clip; fun_prop

theorem clip_in {Q : ℝ} (Q0 : 0 ≤ Q) (x : ℝ) : 0 ≤ clip Q x ∧ clip Q x ≤ Q := ⟨le_max_left _ _, max_le Q0 (min_le_right _ _)⟩

theorem clip_same {Q x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ Q) : clip Q x = x := by rw [clip, min_eq_left h1, max_eq_right h0]

section general
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A symmetric operator, cut off at zero and at `Q`. -/
noncomputable def cap (Q : ℝ) (R : H →L[ℂ] H) : H →L[ℂ] H := apply (fun x => (clip Q x : ℂ)) R

theorem cap_self (Q : ℝ) (R : H →L[ℂ] H) : IsSelfAdjoint (cap Q R) := by
  rw [IsSelfAdjoint, cap, apply, ← cfc_star]
  exact congrArg (fun f => cfc f _) (funext fun z => Complex.conj_ofReal _)

theorem cap_le {Q : ℝ} (Q0 : 0 ≤ Q) (R : H →L[ℂ] H) : ‖cap Q R‖ ≤ Q := norm_cfc_le Q0 fun z _ => by
  rw [Complex.norm_real, Real.norm_of_nonneg (clip_in Q0 _).1]
  exact (clip_in Q0 _).2

theorem cap_carry (Q : ℝ) (U : H ≃ₗᵢ[ℂ] H) {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) : cap Q (carry U R) = carry U (cap Q R) := carry_apply U (Complex.continuous_ofReal.comp (clip_flows Q)) hR

/-- To cut off after a change of the unit. -/
theorem cap_scale (Q : ℝ) {m : ℝ} (m0 : 0 < m) {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) : cap Q R = apply (fun x => (clip Q (m * x) : ℂ)) (((m⁻¹ : ℝ) : ℂ) • R) := by
  have h := cfc_comp_const_mul ((m⁻¹ : ℝ) : ℂ) (fun z : ℂ => (clip Q (m * z.re) : ℂ)) R (by
    exact (Complex.continuous_ofReal.comp ((clip_flows Q).comp (continuous_const.mul Complex.continuous_re))).continuousOn) hR.isStarNormal
  rw [apply, ← h, cap, apply]
  congr 1
  funext z
  show _ = (clip Q (m * (((m⁻¹ : ℝ) : ℂ) * z).re) : ℂ)
  rw [Complex.re_ofReal_mul, mul_inv_cancel_left₀ m0.ne']

theorem cap_little {l : Filter ℝ} {R : ℝ → H →L[ℂ] H} (hR : ∀ c, IsSelfAdjoint (R c)) {M : ℝ} (hM : ∀ c, ‖R c‖ ≤ M) {x : ℝ} {v : ℝ → H} (h : (fun c => R c (v c) - (x : ℂ) • v c) =o[l] v) (Q : ℝ) : (fun c => cap Q (R c) (v c) - (clip Q x : ℂ) • v c) =o[l] v := by
  let m := max (max M |x|) 1
  have m0 : 0 < m := lt_of_lt_of_le one_pos (le_max_right _ _)
  have mM : M ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have mx : |x| ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have f : Continuous fun y => (clip Q (m * y) : ℂ) := Complex.continuous_ofReal.comp ((clip_flows Q).comp (continuous_const.mul continuous_id))
  have s : ∀ c, IsSelfAdjoint (((m⁻¹ : ℝ) : ℂ) • R c) := fun c => IsSelfAdjoint.smul (show IsSelfAdjoint ((m⁻¹ : ℝ) : ℂ) from Complex.conj_ofReal _) (hR c)
  have n : ∀ c, ‖((m⁻¹ : ℝ) : ℂ) • R c‖ ≤ 1 := fun c => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ m0, mul_one]
    exact (hM c).trans mM
  have x1 : |m⁻¹ * x| ≤ 1 := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ m⁻¹), inv_mul_le_iff₀ m0, mul_one]; exact mx
  have o : (fun c => (((m⁻¹ : ℝ) : ℂ) • R c) (v c) - ((m⁻¹ * x : ℝ) : ℂ) • v c) =o[l] v := by
    refine (h.const_smul_left ((m⁻¹ : ℝ) : ℂ)).congr_left fun c => ?_
    show ((m⁻¹ : ℝ) : ℂ) • (R c (v c) - (x : ℂ) • v c) = ((m⁻¹ : ℝ) : ℂ) • R c (v c) - ((m⁻¹ * x : ℝ) : ℂ) • v c
    rw [smul_sub, smul_smul, Complex.ofReal_mul]
  have r := little f s n x1 o
  refine r.congr_left fun c => ?_
  rw [cap_scale Q m0 (hR c), mul_inv_cancel_left₀ m0.ne']
end general

/-- If an operator is sharp, it is sharp after the cut. -/
theorem cap_steady {u : ℝ → Waves} {R : ℝ → Space →L[ℂ] Space} (hR : ∀ c, IsSelfAdjoint (R c)) {x : ℝ} (h : Steady u R (x : ℂ)) {Q : ℝ} (Q0 : 0 ≤ Q) : Steady u (fun c => cap Q (R c)) (clip Q x : ℂ) := by
  refine ⟨⟨Q, fun c => cap_le Q0 _⟩, ?_⟩
  obtain ⟨M, hM⟩ := h.bounded
  exact cap_little hR hM h.acts Q

/-- The motion of the waves at the scale `c`. -/
noncomputable def waves (c : ℝ) : Motion Space where
  go t := time (c * t)
  zero x := by simp only [mul_zero]; exact time_zero x
  add s t x := by simp only [mul_add]; exact time_add _ _ x
  flows x := (Emergent.world.cont x).comp (continuous_const.mul continuous_id)

variable {b : ℝ} (hb : 1 / 2 < b)

/-- **The rate of a clock at the distance `ρ`**, at the start, cut off at `Q`. There is no time in it. -/
noncomputable def pointer (N : ℕ) (Λ Q ρ c : ℝ) : Space →L[ℂ] Space := cap Q (Clocks.rate hb N Λ (ρ, 0) c)

/-- The waves carry it to the rate at the later event. -/
theorem pointer_seen (N : ℕ) {Λ : ℝ} (Λ1 : 1 ≤ Λ) (Q ρ c s : ℝ) (x : Space) : (waves c).seen (pointer hb N Λ Q ρ c) s x = cap Q (Clocks.rate hb N Λ (ρ, s) c) x := by
  have r := rate_carried hb N Λ1 ρ 0 s c
  rw [zero_add] at r
  show time (c * -s) (cap Q (Clocks.rate hb N Λ (ρ, 0) c) (time (c * s) x)) = _
  rw [r, cap_carry Q (going (c * s)) (rate_self hb N Λ (ρ, s) c)]
  have e : carry (going (c * s)) (cap Q (Clocks.rate hb N Λ (ρ, s) c)) (time (c * s) x) = time (c * s) (cap Q (Clocks.rate hb N Λ (ρ, s) c) x) := carry_at (going (c * s)) _ x
  rw [e, ← time_add, show c * -s + c * s = 0 by ring, time_zero]

/-- Two limits, one after the other, may be taken under an integral, if there is a common bound. -/
theorem nested {μ : Measure ℝ} [IsFiniteMeasure μ] {φ : ℕ → ℕ → ℝ → ℝ≥0∞} (hm : ∀ N Λ, Measurable (φ N Λ)) {C : ℝ≥0∞} (hC : C ≠ ∞) (hb : ∀ᵐ s ∂μ, ∀ N Λ, φ N Λ s ≤ C) (h : ∀ᵐ s ∂μ, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N in atTop, ∀ᶠ Λ in atTop, φ N Λ s ≤ ε) {ε : ℝ≥0∞} (ε0 : 0 < ε) : ∀ᶠ N in atTop, ∀ᶠ Λ in atTop, ∫⁻ s, φ N Λ s ∂μ < ε := by
  have fin : ∫⁻ _ : ℝ, C ∂μ ≠ ∞ := by rw [lintegral_const]; exact ENNReal.mul_ne_top hC (measure_ne_top μ _)
  let ψ : ℕ → ℝ → ℝ≥0∞ := fun N s => limsup (fun Λ => φ N Λ s) atTop
  have mψ : ∀ N, Measurable (ψ N) := fun N => Measurable.limsup (hm N)
  have lim : Tendsto (fun N => ∫⁻ s, ψ N s ∂μ) atTop (𝓝 (∫⁻ _ : ℝ, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => C) mψ (fun N => ?_) fin ?_
    · filter_upwards [hb] with s hs using limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun Λ => hs N Λ)
    · filter_upwards [h] with s hs
      refine ENNReal.tendsto_nhds_zero.mpr fun ε ε0 => ?_
      filter_upwards [hs ε ε0] with N hN using limsup_le_of_le (by isBoundedDefault) hN
  rw [lintegral_zero] at lim
  filter_upwards [lim.eventually_lt_const ε0] with N hN
  have f := limsup_lintegral_le (μ := μ) (f := φ N) (fun _ => C) (hm N) (fun Λ => by filter_upwards [hb] with s hs using hs N Λ) fin
  exact eventually_lt_of_limsup_lt (f.trans_lt hN)

/-- If the operators act nearly like a number, they do so on the states of length one. -/
theorem steady_unit {u : ℝ → Waves} {A : ℝ → Space →L[ℂ] Space} {a : ℂ} (h : Steady u A a) : Tendsto (fun c => ‖A c (Superposed.unit u c) - a • Superposed.unit u c‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε ε0
  filter_upwards [isLittleO_iff.mp h.acts (by positivity : 0 < ε / 2)] with c hc
  rw [dist_zero_right, norm_norm, Superposed.unit, map_smul, smul_comm a, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [into.norm_map] at hc
  calc _ ≤ ‖u c‖⁻¹ * (ε / 2 * ‖u c‖) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (‖u c‖⁻¹ * ‖u c‖) * (ε / 2) := by ring
    _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right inv_mul_le_one (by positivity)
    _ < ε := by linarith

theorem steady_one {u : ℝ → Waves} (there : ∀ᶠ c in atTop, u c ≠ 0) {A : ℝ → Space →L[ℂ] Space} {a a' : ℂ} (h : Steady u A a) (h' : Steady u A a') : a = a' := by
  have t := (steady_unit h).add (steady_unit h')
  rw [add_zero] at t
  have c : Tendsto (fun _ : ℝ => ‖a - a'‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
    filter_upwards [Superposed.unit_norm there] with c one
    calc ‖a - a'‖ = ‖(a - a') • Superposed.unit u c‖ := by rw [norm_smul, one, mul_one]
      _ = ‖(A c (Superposed.unit u c) - a' • Superposed.unit u c) - (A c (Superposed.unit u c) - a • Superposed.unit u c)‖ := by rw [sub_smul]; congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans_eq (add_comm _ _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds c))

/-- A power of the size of a sharp observable is always sharp, also if the value lies outside of the bounds. -/
theorem power_always {u : ℝ → Waves} {X Y : ℝ → Waves →ₗ[ℂ] Space} {z : ℂ} (h : Sharp u X Y z) {Λ : ℝ} (Λ1 : 1 ≤ Λ) (p : ℝ) : ∃ r : ℝ, Steady u (fun c => power p Λ (X c)) (r : ℂ) := by
  have cf := power_continuous Λ1 p
  refine ⟨extent Λ (1 + ‖z‖ ^ 2)⁻¹ ^ p, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn cf.continuousOn
    refine ⟨max M 0, fun c => norm_cfc_le (le_max_right _ _) fun w hw => ?_⟩
    exact (hM _ (values (Reciprocal.under_self into (X c)) (under_short _) hw).2).trans (le_max_left _ _)
  · have x1 : |(1 + ‖z‖ ^ 2)⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖z‖])
    exact little cf (fun c => Reciprocal.under_self into (X c)) (fun c => under_short (X c)) x1 h.under

section state
variable {u : ℝ → Waves} {M : Bool → Bool → ℝ → ℂ} {E : ℝ} {H γ : ℝ → ℝ → ℝ} (g : Known u M E H γ) {ρ : ℝ} (ρ0 : 0 < ρ)
include g ρ0

/-- For every number of rows and every bound, the rate has some sharp value at each event. -/
theorem rate_always (N : ℕ) {Λ : ℝ} (Λ1 : 1 ≤ Λ) (τ : ℝ) : ∃ a : ℝ, Steady u (Clocks.rate hb N Λ (ρ, τ)) (a : ℂ) := by
  obtain ⟨r1, t1⟩ := power_always (matrix_sharp g hb (more_continuous N) (x := (ρ, τ)) ρ0.ne') Λ1 (1 / 4)
  obtain ⟨r2, t2⟩ := power_always (matrix_sharp g hb (mode_continuous N) (x := (ρ, τ)) ρ0.ne') Λ1 (-(1 / 8))
  obtain ⟨r3, t3⟩ := power_always (fade_sharp g) Λ1 (-(b * (N + 1) / 2))
  have h := t1.comp (t2.comp t3)
  have h' := (t3.comp t2).comp t1
  have r := h'.comp h
  refine ⟨(r3 * r2) * r1 * (r1 * (r2 * r3)), ?_, ?_⟩
  · obtain ⟨M, hM⟩ := r.bounded
    exact ⟨M, fun c => by rw [Clocks.rate, half_adjoint]; exact hM c⟩
  · push_cast
    refine r.acts.congr_left fun c => ?_
    rw [Clocks.rate, half_adjoint]
    rfl

/-- **The rate along a whole history.** For many rows, a high bound and large scales, the mean error of the rate over the stretch from zero to `T` is as small as one likes. -/
theorem along {T Q : ℝ} (T0 : 0 ≤ T) (hQ : ∀ s ∈ Set.Icc 0 T, swift H γ ρ s ≤ Q) {η : ℝ} (η0 : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ Λ : ℕ in atTop, ∀ᶠ c in atTop, ∫ s in (0 : ℝ)..T, ‖(waves c).seen (pointer hb N Λ Q ρ c) s (Superposed.unit u c) - (swift H γ ρ s : ℂ) • Superposed.unit u c‖ ≤ η := by
  have Q0 : 0 ≤ Q := (Real.exp_pos _).le.trans (hQ 0 ⟨le_rfl, T0⟩)
  have ex : ∀ (N Λ : ℕ) (s : ℝ), ∃ α : ℝ, (0 ≤ α ∧ α ≤ Q) ∧ (1 ≤ Λ → Steady u (fun c => cap Q (Clocks.rate hb N Λ (ρ, s) c)) (α : ℂ)) ∧ (Λ = 0 → α = 0) := fun N Λ s => by
    rcases Nat.eq_zero_or_pos Λ with h | h
    · exact ⟨0, ⟨le_rfl, Q0⟩, fun h' => absurd h' (by omega), fun _ => rfl⟩
    · obtain ⟨a, ha⟩ := rate_always hb g ρ0 N (Λ := Λ) (by exact_mod_cast h) s
      exact ⟨clip Q a, clip_in Q0 a, fun _ => cap_steady (fun c => rate_self hb N Λ _ c) ha Q0, fun h' => absurd h' (by omega)⟩
  choose α αQ αs α0 using ex
  have seen : ∀ (N Λ : ℕ), 1 ≤ Λ → ∀ c s, (waves c).seen (pointer hb N Λ Q ρ c) s (Superposed.unit u c) = cap Q (Clocks.rate hb N Λ (ρ, s) c) (Superposed.unit u c) := fun N Λ h c s => pointer_seen hb N (by exact_mod_cast h) Q ρ c s _
  have flows : ∀ (N Λ : ℕ) c, Continuous fun s => (waves c).seen (pointer hb N Λ Q ρ c) s (Superposed.unit u c) := fun N Λ c => (waves c).seen_flows _ continuous_const
  have near : ∀ (N Λ : ℕ), 1 ≤ Λ → ∀ s, Tendsto (fun c => ‖(waves c).seen (pointer hb N Λ Q ρ c) s (Superposed.unit u c) - (α N Λ s : ℂ) • Superposed.unit u c‖) atTop (𝓝 0) := fun N Λ h s => by
    simp only [seen N Λ h]
    exact steady_unit (αs N Λ s h)
  have meas : ∀ N Λ, Measurable (α N Λ) := fun N Λ => by
    rcases Nat.eq_zero_or_pos Λ with h | h
    · rw [show α N Λ = fun _ => 0 from funext fun s => α0 N Λ s h]; exact measurable_const
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) s => (⟪Superposed.unit u n, (waves n).seen (pointer hb N Λ Q ρ n) s (Superposed.unit u n)⟫_ℂ).re) (fun n => (Complex.continuous_re.comp (continuous_const.inner (flows N Λ n))).measurable) (tendsto_pi_nhds.mpr fun s => ?_)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ((near N Λ h s).comp tendsto_natCast_atTop_atTop))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (Superposed.unit_norm g.there)] with n one
    set v := Superposed.unit u (n : ℝ)
    set w := (waves n).seen (pointer hb N Λ Q ρ n) s v
    have e : (⟪v, w⟫_ℂ).re - α N Λ s = (⟪v, w - (α N Λ s : ℂ) • v⟫_ℂ).re := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, one]
      simp
    rw [e, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq ?_)
    rw [one, one_mul]
    rfl
  have cs : Continuous (swift H γ ρ) := Proper.swift_continuous (g.smooth ρ0)
  have sQ : ∀ s ∈ Set.Icc 0 T, ∀ N Λ, |α N Λ s - swift H γ ρ s| ≤ Q := fun s hs N Λ => by
    have a := αQ N Λ s
    have b := hQ s hs
    have c : 0 ≤ swift H γ ρ s := (Real.exp_pos _).le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have inside : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), s ∈ Set.Icc 0 T := (ae_restrict_mem measurableSet_Ioc).mono fun s hs => ⟨hs.1.le, hs.2⟩
  have two := nested (μ := volume.restrict (Set.Ioc 0 T)) (φ := fun N Λ s => ENNReal.ofReal |α N Λ s - swift H γ ρ s|) (fun N Λ => (continuous_abs.measurable.comp ((meas N Λ).sub cs.measurable)).ennreal_ofReal) (C := ENNReal.ofReal Q) ENNReal.ofReal_ne_top
    (inside.mono fun s hs N Λ => ENNReal.ofReal_le_ofReal (sQ s hs N Λ))
    (inside.mono fun s hs ε ε0 => by
      have p := ((clip_flows Q).tendsto _).comp (pace_limit g ρ0 s)
      rw [clip_same (show 0 ≤ swift H γ ρ s from (Real.exp_pos _).le) (hQ s hs)] at p
      have p' := (ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.mp p)).eventually_le_const (by rwa [ENNReal.ofReal_zero] : ENNReal.ofReal 0 < ε)
      filter_upwards [p', rate_sharp g hb ρ0 s] with N hN sN
      filter_upwards [tendsto_natCast_atTop_atTop.eventually sN, eventually_ge_atTop 1] with Λ hΛ Λ1
      have e : (α N Λ s : ℂ) = (clip Q (pace M N (ρ, s)) : ℂ) := steady_one g.there (αs N Λ s Λ1) (cap_steady (fun c => rate_self hb N Λ _ c) hΛ Q0)
      rw [Complex.ofReal_inj.mp e]
      exact hN) (ε := ENNReal.ofReal (η / 2)) (ENNReal.ofReal_pos.mpr (by positivity))
  filter_upwards [two] with N two
  filter_upwards [two, eventually_ge_atTop 1] with Λ two Λ1
  have i2 : IntervalIntegrable (fun s => |α N Λ s - swift H γ ρ s|) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T0]
    exact Measure.integrableOn_of_bounded (M := Q) (by simp) (continuous_abs.measurable.comp ((meas N Λ).sub cs.measurable)).aestronglyMeasurable (inside.mono fun s hs => by rw [Real.norm_eq_abs, abs_abs]; exact sQ s hs N Λ)
  have two' : ∫ s in (0 : ℝ)..T, |α N Λ s - swift H γ ρ s| ≤ η / 2 := by
    rw [intervalIntegral.integral_of_le T0, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun s => abs_nonneg _) i2.1.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) two.le
  have m1 : ∀ c, Measurable fun s => ‖(waves c).seen (pointer hb N Λ Q ρ c) s (Superposed.unit u c) - (α N Λ s : ℂ) • Superposed.unit u c‖ := fun c =>
    ((flows N Λ c).stronglyMeasurable.sub ((Complex.continuous_ofReal.measurable.comp (meas N Λ)).stronglyMeasurable.smul_const _)).norm.measurable
  have b1 : ∀ᶠ c in atTop, ∀ s, ‖(waves c).seen (pointer hb N Λ Q ρ c) s (Superposed.unit u c) - (α N Λ s : ℂ) • Superposed.unit u c‖ ≤ 2 * Q := by
    filter_upwards [Superposed.unit_norm g.there] with c one s
    refine (norm_sub_le _ _).trans ?_
    have a := ((waves c).seen_le (pointer hb N Λ Q ρ c) s (Superposed.unit u c)).trans (mul_le_mul_of_nonneg_right (cap_le Q0 _) (norm_nonneg _))
    rw [one, mul_one] at a
    rw [norm_smul, one, mul_one, Complex.norm_real, Real.norm_of_nonneg (αQ N Λ s).1]
    linarith [(αQ N Λ s).2]
  have one' : Tendsto (fun c => ∫ s in (0 : ℝ)..T, ‖(waves c).seen (pointer hb N Λ Q ρ c) s (Superposed.unit u c) - (α N Λ s : ℂ) • Superposed.unit u c‖) atTop (𝓝 (∫ _ in (0 : ℝ)..T, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * Q) (Eventually.of_forall fun c => (m1 c).aestronglyMeasurable) ?_ intervalIntegrable_const (Eventually.of_forall fun s _ => near N Λ Λ1 s)
    filter_upwards [b1] with c hc using Eventually.of_forall fun s _ => by rw [norm_norm]; exact hc s
  rw [intervalIntegral.integral_zero] at one'
  filter_upwards [one'.eventually_le_const (by positivity : 0 < η / 2), b1, Superposed.unit_norm g.there] with c h1 hb1 one
  have i1 : IntervalIntegrable (fun s => ‖(waves c).seen (pointer hb N Λ Q ρ c) s (Superposed.unit u c) - (α N Λ s : ℂ) • Superposed.unit u c‖) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T0]
    exact Measure.integrableOn_of_bounded (M := 2 * Q) (by simp) (m1 c).aestronglyMeasurable (Eventually.of_forall fun s => by rw [norm_norm]; exact hb1 s)
  have c3 : Continuous fun s => ‖(waves c).seen (pointer hb N Λ Q ρ c) s (Superposed.unit u c) - (swift H γ ρ s : ℂ) • Superposed.unit u c‖ := ((flows N Λ c).sub ((Complex.continuous_ofReal.comp cs).smul continuous_const)).norm
  refine (intervalIntegral.integral_mono_on T0 (c3.intervalIntegrable _ _) (i1.add i2) fun s _ => ?_).trans ?_
  · have e : (waves c).seen (pointer hb N Λ Q ρ c) s (Superposed.unit u c) - (swift H γ ρ s : ℂ) • Superposed.unit u c = ((waves c).seen (pointer hb N Λ Q ρ c) s (Superposed.unit u c) - (α N Λ s : ℂ) • Superposed.unit u c) + ((α N Λ s - swift H γ ρ s : ℝ) : ℂ) • Superposed.unit u c := by
      push_cast; rw [sub_smul]; abel
    rw [e]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, one, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · rw [intervalIntegral.integral_add i1 i2]
    linarith
end state

#print axioms clip_flows
#print axioms clip_in
#print axioms clip_same
#print axioms cap_self
#print axioms cap_le
#print axioms cap_carry
#print axioms cap_scale
#print axioms cap_little
#print axioms cap_steady
#print axioms pointer_seen
#print axioms nested
#print axioms steady_unit
#print axioms steady_one
#print axioms power_always
#print axioms rate_always
#print axioms along
end Capped
