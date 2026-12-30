import Proper

/- **The clocks alone fix the spacetime.** Compare the clocks at rest with each other and with nothing else. Suppose that two of the spacetimes from the quantum theory cannot be told apart in this way: one can match the moments of the first with the moments of the second so that all clocks show the same. Then it is the same spacetime, and the match is the trivial one. No time from outside is needed. -/
namespace Readings
open Clocks Proper Twisted Entire Whirl Surds Brinks Priced
open Filter Topology

section state
variable {α ν : ℝ} (α0 : 0 < α) (ν0 : 0 < ν)

omit α0 ν0 in
theorem swift_sq (ρ τ : ℝ) : swift α ν ρ τ ^ 2 = Real.exp (height α ν τ ρ) * Real.exp (Tempo.tempo α ν ρ τ) := by
  rw [swift, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

include α0 ν0

theorem shape_pos (τ : ℝ) : 0 < shape α ν false false τ := by
  have := force_pos α0 ν0
  have := far_pos α0 τ
  have := far_pos (A := α + 2 * ν) (by positivity) τ
  simp only [shape]
  positivity

/-- **The rate of a clock close to the axis.** -/
theorem swift_axis (τ : ℝ) : Tendsto (fun ρ => swift α ν ρ τ ^ 2) (𝓝[>] 0) (𝓝 (shape α ν false false τ)) := by
  have g := (Real.continuous_exp.tendsto _).comp (tempo_axis α0 ν0 τ)
  rw [Real.exp_zero] at g
  have t := (event_axis α0 ν0 τ false false).mul g
  rw [mul_one] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (h : 0 < ρ)
  rw [swift_sq, height, Real.exp_log (show 0 < entry α ν false false τ ρ from (event_pos α0 ν0 h τ).1)]
  rfl

/-- Far away the length along the axis goes to the one of flat space. -/
theorem event_far (τ : ℝ) : Tendsto (fun ρ => event α ν false false ρ τ) atTop (𝓝 1) := by
  have β0 : 0 < α + 2 * ν := by positivity
  obtain ⟨iu, gu, ru⟩ := wide_away α0 τ
  obtain ⟨iv, gv, rv⟩ := wide_away β0 τ
  have O : Tendsto (fun ρ => 1 - τ ^ 2 * (ρ ^ 2 * (wide α ρ τ)⁻¹ * (wide (α + 2 * ν) ρ τ)⁻¹)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub ((ru.mul iv).const_mul (τ ^ 2))
  have V : Tendsto (fun ρ => 1 - τ ^ 2 * (wide (α + 2 * ν) ρ τ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub (iv.const_mul (τ ^ 2))
  have m := (Real.continuous_sqrt.tendsto _).comp (ru.div rv one_ne_zero)
  have l := (Real.continuous_sqrt.tendsto _).comp (((gv.sub gu).mul (V.mul iu)).div O one_ne_zero)
  have all := m.add l
  rw [div_one, Real.sqrt_one, mul_zero, mul_zero, zero_div, Real.sqrt_zero, add_zero] at all
  refine all.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ h
  obtain ⟨u0, v0, p, q, o, f, g, -, -, -⟩ := Tempo.all_pos α0 ν0 h τ
  rw [(event_surds α0 ν0 h τ).1, mid, lean]
  simp only [Function.comp, Pi.div_apply]
  congr 2
  · field_simp
  · have e1 : 1 - τ ^ 2 * (ρ ^ 2 * (wide α ρ τ)⁻¹ * (wide (α + 2 * ν) ρ τ)⁻¹) = (wide α ρ τ * wide (α + 2 * ν) ρ τ - ρ ^ 2 * τ ^ 2) / (wide α ρ τ * wide (α + 2 * ν) ρ τ) := by field_simp
    rw [e1]
    generalize wide α ρ τ * wide (α + 2 * ν) ρ τ - ρ ^ 2 * τ ^ 2 = O' at *
    field_simp
    ring

/-- **The rate of a clock far away.** It is given by the energy of the state. -/
theorem swift_far (τ : ℝ) : Tendsto (fun ρ => swift α ν ρ τ ^ 2) atTop (𝓝 (Real.exp (2 * worth α ν))) := by
  have t := (event_far α0 ν0 τ).mul ((Real.continuous_exp.tendsto _).comp (tempo_far α0 ν0 τ))
  rw [one_mul] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ h
  rw [swift_sq, height, Real.exp_log (show 0 < entry α ν false false τ ρ from (event_pos α0 ν0 h τ).1)]
  rfl

omit α0 ν0 in
/-- The square of the metric on the axis. -/
theorem shape_sq (τ : ℝ) : shape α ν false false τ ^ 2 = ((α + 2 * ν) ^ 2 + τ ^ 2 + (α + 2 * ν) * force α ν) ^ 2 / ((α ^ 2 + τ ^ 2) * ((α + 2 * ν) ^ 2 + τ ^ 2)) := by
  simp only [shape]
  rw [div_pow, mul_pow, far_sq, far_sq]

/-- Late on the axis the wave is gone. -/
theorem shape_late : Tendsto (fun τ => shape α ν false false τ ^ 2) atTop (𝓝 1) := by
  have i : Tendsto (fun τ : ℝ => (τ ^ 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have one : ∀ k : ℝ, Tendsto (fun τ : ℝ => 1 + k * (τ ^ 2)⁻¹) atTop (𝓝 1) := fun k => by simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.add (i.const_mul k)
  have t := ((one ((α + 2 * ν) ^ 2 + (α + 2 * ν) * force α ν)).pow 2).div ((one (α ^ 2)).mul (one ((α + 2 * ν) ^ 2))) (by norm_num)
  rw [one_pow, mul_one, div_one] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with τ h
  rw [shape_sq]
  simp only [Pi.div_apply]
  have : 0 < (α + 2 * ν) ^ 2 := by positivity
  field_simp
  ring
end state

/-- A rule for the comparison of two sizes with the same ratio. -/
theorem larger {A B x m q : ℝ} (A0 : 0 < A) (l : A < B) (x0 : 0 < x) (q1 : 1 < q) (mq : q < m) :
    (x + m * A) ^ 2 / ((A + x) * (q * A + x)) < (x + m * B) ^ 2 / ((B + x) * (q * B + x)) := by
  have B0 : 0 < B := A0.trans l
  have q0 : 0 < q := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
  have e : (x + m * B) ^ 2 * ((A + x) * (q * A + x)) - (x + m * A) ^ 2 * ((B + x) * (q * B + x)) = (B - A) * x * ((2 * m - (1 + q)) * x ^ 2 + (A + B) * (m ^ 2 - q) * x + A * B * m * (m * (1 + q) - 2 * q)) := by ring
  rw [e]
  have h1 : 0 < B - A := sub_pos.mpr l
  have h2 : 0 < 2 * m - (1 + q) := by linarith
  have h3 : 0 < m ^ 2 - q := by nlinarith
  have h4 : 0 < m * (1 + q) - 2 * q := by nlinarith
  have m0 : 0 < m := by linarith
  positivity

section two
variable {α ν α' ν' : ℝ} (α0 : 0 < α) (ν0 : 0 < ν) (α0' : 0 < α') (ν0' : 0 < ν')
include α0 ν0

/-- The metric on the axis from the size `α` and the ratio `k = (α + 2 ν) / α`. -/
theorem shape_ratio {k : ℝ} (e : α + 2 * ν = k * α) (τ : ℝ) : 1 < k ∧ shape α ν false false τ ^ 2 = (τ ^ 2 + (k ^ 2 + k * √(k ^ 2 - 1)) * α ^ 2) ^ 2 / ((α ^ 2 + τ ^ 2) * (k ^ 2 * α ^ 2 + τ ^ 2)) := by
  have k1 : 1 < k := by
    by_contra h
    nlinarith [not_lt.mp h]
  have f : force α ν = α * √(k ^ 2 - 1) := by
    rw [force, e, show (k * α) ^ 2 - α ^ 2 = α ^ 2 * (k ^ 2 - 1) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq α0.le]
  refine ⟨k1, ?_⟩
  rw [shape_sq, f, e]
  congr 1 <;> ring

include α0' ν0'

/-- **The metric on the axis fixes the state.** -/
theorem same_axis (h : ∀ τ, 0 ≤ τ → shape α ν false false τ = shape α' ν' false false τ) : α = α' ∧ ν = ν' := by
  let k := (α + 2 * ν) / α
  let k' := (α' + 2 * ν') / α'
  have e : α + 2 * ν = k * α := (div_mul_cancel₀ _ α0.ne').symm
  have e' : α' + 2 * ν' = k' * α' := (div_mul_cancel₀ _ α0'.ne').symm
  obtain ⟨k1, -⟩ := shape_ratio α0 ν0 e 0
  obtain ⟨k1', -⟩ := shape_ratio α0' ν0' e' 0
  have s0 : ∀ {a n q : ℝ} (_ : 0 < a) (_ : 0 < n) (_ : a + 2 * n = q * a), shape a n false false 0 = q + √(q ^ 2 - 1) := fun {a n q} a0 n0 e => by
    obtain ⟨q1, -⟩ := shape_ratio a0 n0 e 0
    have f : force a n = a * √(q ^ 2 - 1) := by
      rw [force, e, show (q * a) ^ 2 - a ^ 2 = a ^ 2 * (q ^ 2 - 1) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq a0.le]
    have q0 : 0 < q := by linarith
    simp only [shape, far]
    rw [f, e, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq a0.le, Real.sqrt_sq (by positivity)]
    field_simp
  have same : k = k' := by
    have z := h 0 le_rfl
    rw [s0 α0 ν0 e, s0 α0' ν0' e'] at z
    have up : ∀ {a b : ℝ}, 1 < a → a < b → a + √(a ^ 2 - 1) < b + √(b ^ 2 - 1) := fun {a b} a1 ab => add_lt_add_of_lt_of_le ab (Real.sqrt_le_sqrt (by nlinarith))
    rcases lt_trichotomy k k' with l | l | l
    · exact absurd z (up k1 l).ne
    · exact l
    · exact absurd z (up k1' l).ne'
  have one := h 1 zero_le_one
  have two : shape α ν false false 1 ^ 2 = shape α' ν' false false 1 ^ 2 := by rw [one]
  rw [(shape_ratio α0 ν0 e 1).2, (shape_ratio α0' ν0' e' 1).2, ← same, one_pow] at two
  have r0 : 0 < √(k ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have q1 : 1 < k ^ 2 := by nlinarith
  have mq : k ^ 2 < k ^ 2 + k * √(k ^ 2 - 1) := by nlinarith
  have sizes : α = α' := by
    rcases lt_trichotomy α α' with l | l | l
    · exact absurd two (larger (by positivity) (pow_lt_pow_left₀ l α0.le two_ne_zero) one_pos q1 mq).ne
    · exact l
    · exact absurd two (larger (by positivity) (pow_lt_pow_left₀ l α0'.le two_ne_zero) one_pos q1 mq).ne'
  refine ⟨sizes, ?_⟩
  rw [← same, ← sizes, ← e, sizes] at e'
  linarith

/-- **The rates of all clocks fix the state.** -/
theorem rates_fix (h : ∀ ρ, 0 < ρ → ∀ τ, 0 ≤ τ → swift α ν ρ τ = swift α' ν' ρ τ) : α = α' ∧ ν = ν' :=
  same_axis α0 ν0 α0' ν0' fun τ t0 => tendsto_nhds_unique (swift_axis α0 ν0 τ) ((swift_axis α0' ν0' τ).congr' (by
    filter_upwards [self_mem_nhdsWithin] with ρ (r : 0 < ρ)
    rw [h ρ r τ t0]))

omit α0 ν0 in
/-- The match of the moments has a rate. It is the ratio of the rates of any clock. -/
theorem match_rate {θ : ℝ → ℝ} (h : ∀ ρ, 0 < ρ → ∀ T, 0 ≤ T → proper α' ν' ρ (θ T) = proper α ν ρ T) (α0 : 0 < α) (ν0 : 0 < ν) {T : ℝ} (T0 : 0 < T) {ρ : ℝ} (ρ0 : 0 < ρ) :
    HasDerivAt θ (swift α ν ρ T / swift α' ν' ρ (θ T)) T := by
  have up := proper_up α0' ν0' ρ0
  have cont : Continuous (proper α' ν' ρ) := continuous_iff_continuousAt.mpr fun t => (proper_rate α0' ν0' ρ0 t).continuousAt
  have emb : IsEmbedding (proper α' ν' ρ) := up.isEmbedding_of_ordConnected (isPreconnected_range cont).ordConnected
  have near : (fun s => proper α' ν' ρ (θ s)) =ᶠ[𝓝 T] proper α ν ρ := by filter_upwards [lt_mem_nhds T0] with s hs using h ρ ρ0 s hs.le
  have d : HasDerivAt (fun s => proper α' ν' ρ (θ s)) (swift α ν ρ T) T := (proper_rate α0 ν0 ρ0 T).congr_of_eventuallyEq near
  have c : ContinuousAt θ T := emb.continuousAt_iff.mpr d.continuousAt
  have p := proper_rate α0' ν0' ρ0 (θ T)
  have k0 : swift α' ν' ρ (θ T) ≠ 0 := (Real.exp_pos _).ne'
  have ds : Tendsto (fun s => dslope (proper α' ν' ρ) (θ T) (θ s)) (𝓝[≠] T) (𝓝 (swift α' ν' ρ (θ T))) := by
    have := (continuousAt_dslope_same.mpr p.differentiableAt).tendsto.comp (c.tendsto.mono_left nhdsWithin_le_nhds : Tendsto θ (𝓝[≠] T) _)
    rwa [dslope_same, p.deriv] at this
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((hasDerivAt_iff_tendsto_slope.mp d).div ds k0).congr' ?_
  filter_upwards [ds.eventually_ne k0, self_mem_nhdsWithin] with s n (hs : s ≠ T)
  have e := sub_smul_dslope (proper α' ν' ρ) (θ T) (θ s)
  simp only [Pi.div_apply]
  rw [div_eq_iff n, slope_def_field, slope_def_field, ← e, smul_eq_mul]
  ring

/-- **The clocks compared with each other fix the spacetime.** Let `θ` match the moments of one spacetime with those of the other so that each clock shows the same at the matched moments. Then the two are the same, and `θ` changes nothing. -/
theorem relations_fix {θ : ℝ → ℝ} (h : ∀ ρ, 0 < ρ → ∀ T, 0 ≤ T → proper α' ν' ρ (θ T) = proper α ν ρ T) : α' = α ∧ ν' = ν ∧ ∀ T, 0 ≤ T → θ T = T := by
  have rate := fun {T : ℝ} (T0 : 0 < T) {ρ : ℝ} (ρ0 : 0 < ρ) => match_rate α0' ν0' h α0 ν0 T0 ρ0
  let κ := √(Real.exp (2 * worth α ν) / Real.exp (2 * worth α' ν'))
  have κ0 : 0 < κ := Real.sqrt_pos.mpr (by positivity)
  have even : ∀ {T : ℝ}, 0 < T → HasDerivAt θ κ T := fun {T} T0 => by
    have l := (Real.continuous_sqrt.tendsto _).comp ((swift_far α0 ν0 T).div (swift_far α0' ν0' (θ T)) (Real.exp_pos _).ne')
    have c : ∀ᶠ ρ in atTop, (Real.sqrt ∘ ((fun ρ => swift α ν ρ T ^ 2) / fun ρ => swift α' ν' ρ (θ T) ^ 2)) ρ = swift α ν 1 T / swift α' ν' 1 (θ T) := by
      filter_upwards [eventually_gt_atTop 0] with ρ ρ0
      rw [← (rate T0 ρ0).unique (rate T0 one_pos)]
      simp only [Function.comp, Pi.div_apply]
      rw [← div_pow, Real.sqrt_sq (by unfold swift; positivity)]
    have := tendsto_nhds_unique (l.congr' c) tendsto_const_nhds
    rw [show κ = _ from this]
    exact rate T0 one_pos
  have start : θ 0 = 0 := (proper_up α0' ν0' one_pos).injective (by rw [h 1 one_pos 0 le_rfl]; simp [proper])
  have cont : ContinuousWithinAt θ (Set.Ici 0) 0 := by
    have up := proper_up α0' ν0' (one_pos : (0 : ℝ) < 1)
    have c : Continuous (proper α' ν' 1) := continuous_iff_continuousAt.mpr fun t => (proper_rate α0' ν0' one_pos t).continuousAt
    have emb : IsEmbedding (proper α' ν' 1) := up.isEmbedding_of_ordConnected (isPreconnected_range c).ordConnected
    refine emb.continuousWithinAt_iff.mpr ?_
    exact ((proper_rate α0 ν0 one_pos 0).continuousAt.continuousWithinAt).congr (fun T hT => h 1 one_pos T hT) (h 1 one_pos 0 le_rfl)
  have line : ∀ T, 0 ≤ T → θ T = κ * T := fun T T0 => by
    rcases T0.eq_or_lt with rfl | pos
    · rw [start, mul_zero]
    obtain ⟨s, hs, e⟩ := exists_hasDerivAt_eq_slope θ (fun _ => κ) pos (fun x hx => by
      rcases hx.1.eq_or_lt with rfl | p
      · exact cont.mono Set.Icc_subset_Ici_self
      · exact (even p).continuousAt.continuousWithinAt) fun x hx => even hx.1
    rw [start, sub_zero, sub_zero, eq_div_iff pos.ne'] at e
    exact e.symm
  have axis : ∀ {T : ℝ}, 0 < T → κ ^ 2 * shape α' ν' false false (κ * T) = shape α ν false false T := fun {T} T0 => by
    refine tendsto_nhds_unique ((swift_axis α0' ν0' (κ * T)).const_mul (κ ^ 2)) ((swift_axis α0 ν0 T).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ρ (r : 0 < ρ)
    have u := (rate T0 r).unique (even T0)
    rw [line T T0.le, div_eq_iff (by unfold swift; positivity)] at u
    rw [u, mul_pow]
  have κ1 : κ = 1 := by
    have l1 := ((shape_late α0' ν0').comp (tendsto_id.const_mul_atTop κ0)).const_mul (κ ^ 4)
    have l2 := shape_late α0 ν0
    have e := tendsto_nhds_unique (l1.congr' (by
      filter_upwards [eventually_gt_atTop 0] with T T0
      show κ ^ 4 * shape α' ν' false false (κ * T) ^ 2 = shape α ν false false T ^ 2
      rw [← axis T0]
      ring)) l2
    rw [mul_one] at e
    exact (pow_eq_one_iff_of_nonneg κ0.le four_ne_zero).mp e
  have all : ∀ ρ, 0 < ρ → ∀ T, 0 ≤ T → swift α' ν' ρ T = swift α ν ρ T := fun ρ r => by
    have pos : Set.EqOn (swift α' ν' ρ) (swift α ν ρ) (Set.Ioi 0) := fun T (T0 : 0 < T) => by
      have u := (rate T0 r).unique (even T0)
      rw [line T T0.le, κ1, one_mul, div_eq_iff (by unfold swift; positivity), one_mul] at u
      exact u.symm
    have cl := pos.closure (swift_continuous α0' ν0' r) (swift_continuous α0 ν0 r)
    rw [closure_Ioi] at cl
    exact fun T T0 => cl T0
  obtain ⟨a, b⟩ := rates_fix α0' ν0' α0 ν0 all
  exact ⟨a, b, fun T T0 => by rw [line T T0, κ1, one_mul]⟩
end two

#print axioms swift_sq
#print axioms shape_pos
#print axioms swift_axis
#print axioms event_far
#print axioms swift_far
#print axioms shape_sq
#print axioms shape_late
#print axioms larger
#print axioms shape_ratio
#print axioms same_axis
#print axioms rates_fix
#print axioms match_rate
#print axioms relations_fix
end Readings
