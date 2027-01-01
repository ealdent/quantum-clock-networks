import Definite

/- **The clocks alone fix the spacetime.** Compare the clocks at rest with each other and with nothing else. Suppose that two of the spacetimes from the quantum theory cannot be told apart in this way: one can match the moments of the first with the moments of the second so that all clocks show the same. Then it is the same spacetime, and the match is the trivial one. No time from outside is needed. This is proved for the states with both polarizations, and for the states with any number of pulses. -/
namespace Readings
open Clocks Proper Definite Twisted Entire Whirl Surds Brinks Priced Weber Pulses Clockrate
open Filter Topology

/-- **What a wave does at the ends of space and time.** On the axis `γ` is zero, and `h` is the height there. Far away the clocks run at a rate that the energy gives. Late on the axis the wave is gone. -/
structure Ends (H γ : ℝ → ℝ → ℝ) (E : ℝ) (h : ℝ → ℝ) : Prop where
  smooth : ∀ {ρ : ℝ}, 0 < ρ → Continuous fun τ => H τ ρ + γ τ ρ
  axis : ∀ τ, Tendsto (fun ρ => H τ ρ + γ τ ρ) (𝓝[>] 0) (𝓝 (h τ))
  far : ∀ τ, Tendsto (fun ρ => H τ ρ + γ τ ρ) atTop (𝓝 (2 * E))
  late : Tendsto h atTop (𝓝 0)

section ends
variable {H γ H' γ' : ℝ → ℝ → ℝ} {E E' : ℝ} {h h' : ℝ → ℝ} (a : Ends H γ E h) (a' : Ends H' γ' E' h') {θ : ℝ → ℝ}
include a a'

/-- The match of the moments has a rate. It is the ratio of the rates of any clock. -/
theorem match_rate (m : ∀ ρ, 0 < ρ → ∀ T, 0 ≤ T → proper H' γ' ρ (θ T) = proper H γ ρ T) {T : ℝ} (T0 : 0 < T) {ρ : ℝ} (ρ0 : 0 < ρ) :
    HasDerivAt θ (Real.exp (((H T ρ + γ T ρ) - (H' (θ T) ρ + γ' (θ T) ρ)) / 2)) T := by
  have up := proper_up (a'.smooth ρ0)
  have cont : Continuous (proper H' γ' ρ) := continuous_iff_continuousAt.mpr fun t => (proper_rate (a'.smooth ρ0) t).continuousAt
  have emb : IsEmbedding (proper H' γ' ρ) := up.isEmbedding_of_ordConnected (isPreconnected_range cont).ordConnected
  have near : (fun s => proper H' γ' ρ (θ s)) =ᶠ[𝓝 T] proper H γ ρ := by filter_upwards [lt_mem_nhds T0] with s hs using m ρ ρ0 s hs.le
  have d : HasDerivAt (fun s => proper H' γ' ρ (θ s)) (swift H γ ρ T) T := (proper_rate (a.smooth ρ0) T).congr_of_eventuallyEq near
  have c : ContinuousAt θ T := emb.continuousAt_iff.mpr d.continuousAt
  have p := proper_rate (a'.smooth ρ0) (θ T)
  have k0 : swift H' γ' ρ (θ T) ≠ 0 := (Real.exp_pos _).ne'
  have ds : Tendsto (fun s => dslope (proper H' γ' ρ) (θ T) (θ s)) (𝓝[≠] T) (𝓝 (swift H' γ' ρ (θ T))) := by
    have := (continuousAt_dslope_same.mpr p.differentiableAt).tendsto.comp (c.tendsto.mono_left nhdsWithin_le_nhds : Tendsto θ (𝓝[≠] T) _)
    rwa [dslope_same, p.deriv] at this
  have q : Real.exp (((H T ρ + γ T ρ) - (H' (θ T) ρ + γ' (θ T) ρ)) / 2) = swift H γ ρ T / swift H' γ' ρ (θ T) := by
    rw [swift, swift, ← Real.exp_sub]
    congr 1
    ring
  rw [hasDerivAt_iff_tendsto_slope, q]
  refine ((hasDerivAt_iff_tendsto_slope.mp d).div ds k0).congr' ?_
  filter_upwards [ds.eventually_ne k0, self_mem_nhdsWithin] with s n (hs : s ≠ T)
  have e := sub_smul_dslope (proper H' γ' ρ) (θ T) (θ s)
  simp only [Pi.div_apply]
  rw [div_eq_iff n, slope_def_field, slope_def_field, ← e, smul_eq_mul]
  ring

/-- **The clocks compared with each other fix their rates.** Let `θ` match the moments of one wave with those of the other so that each clock shows the same at the matched moments. Then `θ` changes nothing, the energies are the same, and every clock runs at the same rate in both. -/
theorem relations_same (m : ∀ ρ, 0 < ρ → ∀ T, 0 ≤ T → proper H' γ' ρ (θ T) = proper H γ ρ T) :
    (∀ T, 0 ≤ T → θ T = T) ∧ E' = E ∧ (∀ T, 0 ≤ T → h' T = h T) ∧ ∀ ρ, 0 < ρ → ∀ T, 0 ≤ T → H' T ρ + γ' T ρ = H T ρ + γ T ρ := by
  have rate := fun {T : ℝ} (T0 : 0 < T) {ρ : ℝ} (ρ0 : 0 < ρ) => match_rate a a' m T0 ρ0
  have even : ∀ {T : ℝ}, 0 < T → HasDerivAt θ (Real.exp (E - E')) T := fun {T} T0 => by
    have l := (Real.continuous_exp.tendsto _).comp (((a.far T).sub (a'.far (θ T))).div_const 2)
    rw [show (2 * E - 2 * E') / 2 = E - E' by ring] at l
    have c : ∀ᶠ ρ in atTop, (Real.exp ∘ fun ρ => ((H T ρ + γ T ρ) - (H' (θ T) ρ + γ' (θ T) ρ)) / 2) ρ = Real.exp (((H T 1 + γ T 1) - (H' (θ T) 1 + γ' (θ T) 1)) / 2) := by
      filter_upwards [eventually_gt_atTop 0] with ρ ρ0 using (rate T0 ρ0).unique (rate T0 one_pos)
    rw [tendsto_nhds_unique (l.congr' c) tendsto_const_nhds]
    exact rate T0 one_pos
  have gap : ∀ {T : ℝ}, 0 < T → ∀ {ρ : ℝ}, 0 < ρ → (H T ρ + γ T ρ) - (H' (θ T) ρ + γ' (θ T) ρ) = 2 * (E - E') := fun {T} T0 {ρ} ρ0 => by
    have := Real.exp_injective ((rate T0 ρ0).unique (even T0))
    linarith
  have start : θ 0 = 0 := (proper_up (a'.smooth one_pos)).injective (by rw [m 1 one_pos 0 le_rfl]; simp [proper])
  have cont : ContinuousWithinAt θ (Set.Ici 0) 0 := by
    have up := proper_up (a'.smooth one_pos)
    have c : Continuous (proper H' γ' 1) := continuous_iff_continuousAt.mpr fun t => (proper_rate (a'.smooth one_pos) t).continuousAt
    have emb : IsEmbedding (proper H' γ' 1) := up.isEmbedding_of_ordConnected (isPreconnected_range c).ordConnected
    refine emb.continuousWithinAt_iff.mpr ?_
    exact ((proper_rate (a.smooth one_pos) 0).continuousAt.continuousWithinAt).congr (fun T hT => m 1 one_pos T hT) (m 1 one_pos 0 le_rfl)
  have line : ∀ T, 0 ≤ T → θ T = Real.exp (E - E') * T := fun T T0 => by
    rcases T0.eq_or_lt with rfl | pos
    · rw [start, mul_zero]
    obtain ⟨s, hs, e⟩ := exists_hasDerivAt_eq_slope θ (fun _ => Real.exp (E - E')) pos (fun x hx => by
      rcases hx.1.eq_or_lt with rfl | p
      · exact cont.mono Set.Icc_subset_Ici_self
      · exact (even p).continuousAt.continuousWithinAt) fun x hx => even hx.1
    rw [start, sub_zero, sub_zero, eq_div_iff pos.ne'] at e
    exact e.symm
  have axis : ∀ {T : ℝ}, 0 < T → h T - h' (θ T) = 2 * (E - E') := fun {T} T0 => by
    refine tendsto_nhds_unique ((a.axis T).sub (a'.axis (θ T))) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ρ (r : 0 < ρ) using (gap T0 r).symm
  have same : E' = E := by
    have l1 := a.late.sub (a'.late.comp (tendsto_id.const_mul_atTop (Real.exp_pos (E - E'))))
    rw [sub_zero] at l1
    have e := tendsto_nhds_unique (l1.congr' (by
      filter_upwards [eventually_gt_atTop 0] with T T0
      have := axis T0
      rw [line T T0.le] at this
      exact this)) tendsto_const_nhds
    linarith
  subst same
  have id : ∀ T, 0 ≤ T → θ T = T := fun T T0 => by rw [line T T0, sub_self, Real.exp_zero, one_mul]
  have all : ∀ ρ, 0 < ρ → ∀ T, 0 ≤ T → H' T ρ + γ' T ρ = H T ρ + γ T ρ := fun ρ r => by
    have pos : Set.EqOn (fun T => H' T ρ + γ' T ρ) (fun T => H T ρ + γ T ρ) (Set.Ioi 0) := fun T (T0 : 0 < T) => by
      have := gap T0 r
      rw [id T T0.le] at this
      show H' T ρ + γ' T ρ = H T ρ + γ T ρ
      linarith
    have cl := pos.closure (a'.smooth r) (a.smooth r)
    rw [closure_Ioi] at cl
    exact fun T T0 => cl T0
  refine ⟨id, rfl, fun T T0 => tendsto_nhds_unique (a'.axis T) ((a.axis T).congr' ?_), all⟩
  filter_upwards [self_mem_nhdsWithin] with ρ (r : 0 < ρ) using (all ρ r T T0).symm

/-- If no clock tells the two waves apart, the rates are the same. -/
theorem same_rates (m : ∀ ρ, 0 < ρ → ∀ T, 0 ≤ T → proper H γ ρ T = proper H' γ' ρ T) : (∀ T, 0 ≤ T → h' T = h T) ∧ ∀ ρ, 0 < ρ → ∀ T, 0 ≤ T → H' T ρ + γ' T ρ = H T ρ + γ T ρ :=
  (relations_same a a' (θ := id) fun ρ r T t => (m ρ r T t).symm).2.2
end ends

section state
variable {α ν : ℝ} (α0 : 0 < α) (ν0 : 0 < ν)
include α0 ν0

theorem shape_pos (τ : ℝ) : 0 < shape α ν false false τ := by
  have := force_pos α0 ν0
  have := far_pos α0 τ
  have := far_pos (A := α + 2 * ν) (by positivity) τ
  simp only [shape]
  positivity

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

/-- **The ends of the wave with both polarizations.** -/
theorem turned_ends : Ends (height α ν) (fun τ ρ => Tempo.tempo α ν ρ τ) (worth α ν) fun τ => Real.log (shape α ν false false τ) where
  smooth ρ0 := (turned_known α0 ν0).smooth ρ0
  axis τ := by
    have t := ((event_axis α0 ν0 τ false false).log (shape_pos α0 ν0 τ).ne').add (tempo_axis α0 ν0 τ)
    rwa [add_zero] at t
  far τ := by
    have t := ((event_far α0 ν0 τ).log one_ne_zero).add (tempo_far α0 ν0 τ)
    rwa [Real.log_one, zero_add] at t
  late := by
    have t := ((shape_late α0 ν0).log one_ne_zero).div_const 2
    rw [Real.log_one, zero_div] at t
    refine t.congr fun τ => ?_
    rw [Real.log_pow]
    push_cast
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

/-- **The clocks compared with each other fix the state with both polarizations.** Let `θ` match the moments of one of these spacetimes with those of another one so that each clock shows the same at the matched moments. Then the two are the same, and `θ` changes nothing. -/
theorem relations_fix {θ : ℝ → ℝ} (h : ∀ ρ, 0 < ρ → ∀ T, 0 ≤ T → proper (height α' ν') (fun τ ρ => Tempo.tempo α' ν' ρ τ) ρ (θ T) = proper (height α ν) (fun τ ρ => Tempo.tempo α ν ρ τ) ρ T) : α' = α ∧ ν' = ν ∧ ∀ T, 0 ≤ T → θ T = T := by
  obtain ⟨id, -, axis, -⟩ := relations_same (turned_ends α0 ν0) (turned_ends α0' ν0') h
  obtain ⟨a, b⟩ := same_axis α0' ν0' α0 ν0 fun τ t => Real.log_injOn_pos (shape_pos α0' ν0' τ) (shape_pos α0 ν0 τ) (axis τ t)
  exact ⟨a, b, id⟩
end two

section pulses
variable {L L' : List (ℂ × ℝ)} (hL : ∀ p ∈ L, 0 < p.1.re) (hL' : ∀ p ∈ L', 0 < p.1.re)

/-- Late on the axis every pulse is gone. -/
theorem rise_late (L : List (ℂ × ℝ)) : Tendsto (rise L) atTop (𝓝 0) := by
  induction L with
  | nil => exact tendsto_const_nhds.congr fun τ => by simp [rise]
  | cons p L ih =>
    have one : Tendsto (fun τ : ℝ => 2 * p.2 * ((p.1 + τ * Complex.I)⁻¹).re) atTop (𝓝 0) := by
      have big : Tendsto (fun τ : ℝ => ‖p.1 + τ * Complex.I‖) atTop atTop := by
        refine tendsto_atTop_mono (fun τ => ?_) (tendsto_atTop_add_const_left atTop p.1.im tendsto_id)
        have := (le_abs_self _).trans (Complex.abs_im_le_norm (p.1 + τ * Complex.I))
        simpa using this
      have z : Tendsto (fun τ : ℝ => (p.1 + τ * Complex.I)⁻¹) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr ((tendsto_inv_atTop_zero.comp big).congr fun τ => (norm_inv _).symm)
      simpa using ((Complex.continuous_re.tendsto _).comp z).const_mul (2 * p.2)
    have t := one.add ih
    rw [add_zero] at t
    exact t.congr fun τ => by simp [rise]

/-- Far away the length along the axis goes to the one of flat space. -/
theorem height_far {L : List (ℂ × ℝ)} (hL : ∀ p ∈ L, 0 < p.1.re) (τ : ℝ) : Tendsto (fun ρ => height L ρ τ) atTop (𝓝 0) := by
  induction L with
  | nil => exact tendsto_const_nhds.congr fun τ => by simp [Pulses.height]
  | cons p L ih =>
    have z : Tendsto (fun r : ℝ => (root p.1 r τ)⁻¹) atTop (𝓝 0) := by
      have i : Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto _).comp tendsto_inv_atTop_zero
        rwa [Complex.ofReal_zero] at this
      have t := ((root_far (hL p List.mem_cons_self) τ).inv₀ one_ne_zero).mul i
      rw [mul_zero] at t
      refine t.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r r0
      have : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
      rw [inv_div]
      push_cast
      field_simp
    have one : Tendsto (fun r : ℝ => 2 * p.2 * ((root p.1 r τ)⁻¹).re) atTop (𝓝 0) := by simpa using ((Complex.continuous_re.tendsto _).comp z).const_mul (2 * p.2)
    have t := one.add (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))
    rw [add_zero] at t
    exact t.congr fun ρ => by simp [Pulses.height]

include hL

/-- **The ends of the wave with any number of pulses.** -/
theorem train_ends : Ends (tall L) (quick L) (Fleet.energy L) (rise L) where
  smooth {ρ} _ := (continuous_iff_continuousAt.mpr fun t => (height_time hL ρ t).continuousAt).add (continuous_iff_continuousAt.mpr fun t => (gamma_time hL ρ t).continuousAt)
  axis τ := by
    have t := ((height_space hL 0 τ).continuousAt.tendsto.add (gamma_space hL 0 τ).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [height_axis τ hL, gamma_axis, add_zero] at t
  far τ := by
    have t := (height_far hL τ).add (gamma_far hL τ)
    rwa [zero_add] at t
  late := rise_late L

/-- The height at an event is the average of the height on the axis. -/
theorem height_mean (ρ τ : ℝ) : height L ρ τ = ∫ θ, rise L (τ + ρ * Real.cos θ) ∂Least.around := by
  have g := swell_good ρ τ hL
  have m := Least.middle g
  rw [swell_zero] at m
  have c : Continuous fun θ => swell L ρ τ (Least.rim θ) := g.continuous
  have r : ∫ θ, (swell L ρ τ (Least.rim θ)).re ∂Least.around = 0 := by
    have := Complex.reCLM.integral_comp_comm (Least.averaged c)
    rw [m] at this
    exact this.trans Complex.zero_re
  have k : ∫ _, height L ρ τ ∂Least.around = height L ρ τ := by
    have := Least.middle (Least.Good.const (height L ρ τ : ℂ))
    rw [integral_complex_ofReal] at this
    exact_mod_cast this
  have s : ∫ θ, rise L (τ + ρ * Real.cos θ) ∂Least.around = ∫ θ, (height L ρ τ + (swell L ρ τ (Least.rim θ)).re) ∂Least.around := MeasureTheory.integral_congr_ae (Eventually.of_forall fun θ => rise_around ρ τ hL θ)
  have add := MeasureTheory.integral_add (μ := Least.around) (f := fun _ => height L ρ τ) (g := fun θ => (swell L ρ τ (Least.rim θ)).re) (Least.averaged continuous_const) (Least.averaged (Complex.continuous_re.comp c))
  rw [s, add, k, r, add_zero]

include hL'

/-- **The height on the axis for positive times fixes the wave everywhere.** -/
theorem same_wave (h : ∀ τ, 0 ≤ τ → rise L' τ = rise L τ) : height L' = height L ∧ gamma L' = gamma L := by
  have analytic : ∀ {L : List (ℂ × ℝ)}, (∀ p ∈ L, 0 < p.1.re) → AnalyticOnNhd ℝ (rise L) Set.univ := fun {L} hL τ _ => by
    induction L with
    | nil => exact (analyticAt_const (v := (0 : ℝ))).congr (Eventually.of_forall fun τ => by simp [rise])
    | cons p L ih =>
      have n : p.1 + τ * Complex.I ≠ 0 := fun h => by
        have := congrArg Complex.re h
        simp at this
        linarith [hL p List.mem_cons_self]
      have a : AnalyticAt ℝ (fun τ : ℝ => (p.1 + τ * Complex.I)⁻¹) τ := (analyticAt_const.add ((Complex.ofRealCLM.analyticAt τ).mul analyticAt_const)).inv n
      have b : AnalyticAt ℝ (fun τ : ℝ => 2 * p.2 * ((p.1 + τ * Complex.I)⁻¹).re) τ := analyticAt_const.mul ((Complex.reCLM.analyticAt _).comp a)
      exact (b.add (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))).congr (Eventually.of_forall fun τ => by simp [rise])
  have all : rise L' = rise L := (analytic hL').eq_of_eventuallyEq (analytic hL) (z₀ := 1) (by filter_upwards [lt_mem_nhds one_pos] with τ t using h τ t.le)
  have e : height L' = height L := by
    funext ρ τ
    rw [height_mean hL', height_mean hL, all]
  refine ⟨e, ?_⟩
  funext ρ τ
  have dT : ∀ ρ, heightT L' ρ τ = heightT L ρ τ := fun ρ => (height_time hL' ρ τ).unique (by rw [e]; exact height_time hL ρ τ)
  have dR : ∀ ρ, heightR L' ρ τ = heightR L ρ τ := fun ρ => (height_space hL' ρ τ).unique (by simp only [e]; exact height_space hL ρ τ)
  have flat : ∀ ρ, HasDerivAt (fun ρ => gamma L' ρ τ - gamma L ρ τ) 0 ρ := fun ρ => by
    have d := (gamma_space hL' ρ τ).sub (gamma_space hL ρ τ)
    rwa [dT, dR, sub_self] at d
  have c := is_const_of_deriv_eq_zero (fun ρ => (flat ρ).differentiableAt) (fun ρ => (flat ρ).deriv) ρ 0
  simp only [gamma_axis, sub_zero] at c
  exact sub_eq_zero.mp c

/-- **The clocks compared with each other fix the spacetime, for any number of pulses.** Take two waves of this kind. Each may have any finite number of pulses with any strength, width and instant. Let `θ` match the moments of one with those of the other so that each clock at rest shows the same at the matched moments. Then the metric is the same at every event, before the time zero too, and `θ` changes nothing. -/
theorem pulses_fix {θ : ℝ → ℝ} (h : ∀ ρ, 0 < ρ → ∀ T, 0 ≤ T → proper (tall L') (quick L') ρ (θ T) = proper (tall L) (quick L) ρ T) : Curvature.metric (tall L') (quick L') = Curvature.metric (tall L) (quick L) ∧ ∀ T, 0 ≤ T → θ T = T := by
  obtain ⟨id, -, axis, -⟩ := relations_same (train_ends hL) (train_ends hL') h
  obtain ⟨a, b⟩ := same_wave hL hL' axis
  have a' : tall L' = tall L := by unfold tall; rw [a]
  have b' : quick L' = quick L := by unfold quick; rw [b]
  exact ⟨by rw [a', b'], id⟩
end pulses

#print axioms match_rate
#print axioms relations_same
#print axioms same_rates
#print axioms shape_pos
#print axioms event_far
#print axioms shape_sq
#print axioms shape_late
#print axioms turned_ends
#print axioms larger
#print axioms shape_ratio
#print axioms same_axis
#print axioms relations_fix
#print axioms rise_late
#print axioms height_far
#print axioms train_ends
#print axioms height_mean
#print axioms same_wave
#print axioms pulses_fix
end Readings
