import Everyuniverse
import Twohistories

/- **Time comes out of every state of a universe with the content of ours.**

Here the conditions of `Everysize` are met by a universe with light `r`, matter `m`, curvature `k` and the energy of empty space `e`, as in Friedmann's equation (`calm`). If none of them is negative and there is matter, the universe never stops (`always`). Ours is of this kind, as far as is known, if space is flat.

**What is proved.** Take any two sizes `0 ≤ α < β` between which the universe does not stop. If there is light, `α` may be zero. Then there is a number `C` that does not depend on the state or on `K`, and for every large enough `K`:

`every_state`: each solution of the equation without time has an expanding and a contracting part, and the content of each follows Schrödinger's equation up to `C / K²` in the square of the norm.

`body_ages`: if the content is a body at rest, it is a clock that shows the time `τ` of relativity. There is one function `τ` for all states.

What this does not show. At the size zero the two parts are not tied to each other here. `Onestory` does this with a condition. Without light `p` is zero there, and then `α` has to be above zero. The energies `H` and `L` are bounded. Gravity has only the size of space. Which part we are in, the expanding or the contracting one, is not explained. -/
namespace Everyage
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Askedsizes Branches Branchtime Onesize Sizeweight Everysize Everyuniverse Topology

/-- The function `p` of a universe with light `r`, matter `m`, curvature `k` and energy of empty space `e`. -/
noncomputable def speed (r m k e a : ℝ) : ℝ := √(friedmann r m k e a)
/-- The first and the second slope of Friedmann's right side. -/
noncomputable def fried₁ (m k e a : ℝ) : ℝ := m + 2 * k * a + 4 * e * a ^ 3
noncomputable def fried₂ (k e a : ℝ) : ℝ := 2 * k + 12 * e * a ^ 2
noncomputable def speed₁ (r m k e a : ℝ) : ℝ := fried₁ m k e a / (2 * speed r m k e a)
noncomputable def speed₂ (r m k e a : ℝ) : ℝ := (fried₂ k e a * (2 * speed r m k e a) - fried₁ m k e a * (2 * speed₁ r m k e a)) / (2 * speed r m k e a) ^ 2
/-- The phase of the universe, counted from the first size. -/
noncomputable def phase (r m k e α a : ℝ) : ℝ := ∫ s in α..a, speed r m k e s

theorem fried_cont (r m k e : ℝ) : Continuous (friedmann r m k e) := by unfold friedmann; fun_prop
theorem speed_cont (r m k e : ℝ) : Continuous (speed r m k e) := Real.continuous_sqrt.comp (fried_cont r m k e)

theorem fried_moves (r m k e a : ℝ) : HasDerivAt (friedmann r m k e) (fried₁ m k e a) a := by
  unfold friedmann fried₁
  refine ((((hasDerivAt_id a).const_mul m).const_add r).add (((hasDerivAt_id a).pow 2).const_mul k) |>.add (((hasDerivAt_id a).pow 4).const_mul e)).congr_deriv ?_
  simp only [id]
  push_cast
  ring

theorem fried₁_moves (m k e a : ℝ) : HasDerivAt (fried₁ m k e) (fried₂ k e a) a := by
  unfold fried₁ fried₂
  refine ((((hasDerivAt_id a).const_mul (2 * k)).const_add m).add (((hasDerivAt_id a).pow 3).const_mul (4 * e))).congr_deriv ?_
  simp only [id]
  push_cast
  ring

variable {r m k e α β : ℝ}

theorem speed_moves {a : ℝ} (pos : 0 < friedmann r m k e a) : HasDerivAt (speed r m k e) (speed₁ r m k e a) a := (fried_moves r m k e a).sqrt pos.ne'

theorem speed₁_moves {a : ℝ} (pos : 0 < friedmann r m k e a) : HasDerivAt (speed₁ r m k e) (speed₂ r m k e a) a :=
  (fried₁_moves m k e a).div ((speed_moves pos).const_mul 2) (by have := Real.sqrt_pos.mpr pos; unfold speed; positivity)

theorem phase_moves (r m k e α a : ℝ) : HasDerivAt (phase r m k e α) (speed r m k e a) a :=
  intervalIntegral.integral_hasDerivAt_right ((speed_cont r m k e).intervalIntegrable _ _) ((speed_cont r m k e).stronglyMeasurableAtFilter _ _) (speed_cont r m k e).continuousAt

/-- If no part is negative and there is some matter, the sizes never stop growing. -/
theorem always (r0 : 0 ≤ r) (m0 : 0 < m) (k0 : 0 ≤ k) (e0 : 0 ≤ e) {a : ℝ} (a0 : 0 < a) : 0 < friedmann r m k e a := by unfold friedmann; positivity

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem filled_self {H L : W →L[ℂ] W} (sH : adjoint H = H) (sL : adjoint L = L) (a : ℝ) : adjoint (filled H L a) = filled H L a := by
  have e : filled H L a = (a : ℂ) • H + L := by rw [filled, Complex.coe_smul]
  rw [e, map_add, map_smulₛₗ, sH, sL, Complex.conj_ofReal]

/-- **A universe like ours meets all conditions**, between any two sizes between which it does not stop. The bounds do not depend on `K`, so `K` only has to be large enough. -/
theorem calm (ab : α < β) (α0 : 0 ≤ α) (pos : ∀ a ∈ Icc α β, 0 < friedmann r m k e a) {H L : W →L[ℂ] W} (sH : adjoint H = H) (sL : adjoint L = L) :
    ∃ δ P P₂ M M₁ K₀ : ℝ, 0 < δ ∧ 0 < K₀ ∧ ∀ K, K₀ ≤ K → Calm K (speed r m k e) (speed₁ r m k e) (speed₂ r m k e) (phase r m k e α) (fun a => P / δ * a) (fun _ => P / δ) (filled H L) (fun _ => H) α β δ P P₂ M M₁ := by
  have sp : ∀ a ∈ Icc α β, 0 < speed r m k e a := fun a ha => Real.sqrt_pos.mpr (pos a ha)
  have c₁ : ContinuousOn (speed₁ r m k e) (Icc α β) := fun a ha => (speed₁_moves (pos a ha)).continuousAt.continuousWithinAt
  have cf₁ : Continuous (fried₁ m k e) := by unfold fried₁; fun_prop
  have cf₂ : Continuous (fried₂ k e) := by unfold fried₂; fun_prop
  have cs := (speed_cont r m k e).continuousOn (s := Icc α β)
  have c₂ : ContinuousOn (speed₂ r m k e) (Icc α β) := ((cf₂.continuousOn.mul (continuousOn_const.mul cs)).sub (cf₁.continuousOn.mul (continuousOn_const.mul c₁))).div ((continuousOn_const.mul cs).pow 2) fun a ha => by
    have := sp a ha
    positivity
  obtain ⟨b, hb, low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab.le) cs
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn c₁
  obtain ⟨P₂, hP₂⟩ := isCompact_Icc.exists_bound_of_continuousOn c₂
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = speed r m k e b := ⟨_, rfl⟩
  have δ0 : 0 < δ := hδ ▸ sp b hb
  have P0 : 0 ≤ P := (norm_nonneg _).trans (hP b hb)
  have T0 : 0 < β - α := sub_pos.mpr ab
  have β0 : 0 < β := α0.trans_lt ab
  refine ⟨δ, P, P₂, β * ‖H‖ + ‖L‖, ‖H‖, (4 * (β * ‖H‖ + ‖L‖) + 4 * ‖H‖ * (β - α) + 1) / δ ^ 2, δ0, by positivity, fun K hK => ?_⟩
  have big := (div_le_iff₀ (by positivity : 0 < δ ^ 2)).mp hK
  have n1 : 0 ≤ 4 * ‖H‖ * (β - α) := by positivity
  have n2 : 0 ≤ 4 * (β * ‖H‖ + ‖L‖) := by positivity
  exact {
    K0 := lt_of_lt_of_le (by positivity) hK
    δ0 := δ0
    low := fun a ha => hδ ▸ low ha
    dp := fun a ha => speed_moves (pos a ha)
    dp₁ := fun a ha => speed₁_moves (pos a ha)
    hP := hP
    hP₂ := hP₂
    dσ := fun a _ => phase_moves r m k e α a
    dl := fun a _ => by simpa using (hasDerivAt_id a).const_mul (P / δ)
    hl := fun a ha => (hP a ha).trans (by
      have := mul_le_mul_of_nonneg_left (hδ ▸ low ha : δ ≤ speed r m k e a) (by positivity : 0 ≤ P / δ)
      rwa [div_mul_cancel₀ _ δ0.ne'] at this)
    self := fun a _ => filled_self sH sL a
    dh := fun a _ => by
      have := ((hasDerivAt_id a).smul_const H).add_const L
      rwa [one_smul] at this
    hM := fun a ha => by
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (α0.trans ha.1)]
      exact mul_le_mul_of_nonneg_right ha.2 (norm_nonneg _)
    hM₁ := fun _ _ => le_rfl
    big := by linarith
    big₁ := by linarith }

/-- Schrödinger's equation for the content has a solution for every start. The sign `z` is `-1` for the expanding and `1` for the contracting universe. -/
theorem goes {δ : ℝ} (δ0 : 0 < δ) (low : ∀ a ∈ Icc α β, δ ≤ speed r m k e a) (H L : W →L[ℂ] W) (z : ℂ) (x : W) :
    ∃ v : ℝ → W, v α = x ∧ ∀ a ∈ Icc α β, HasDerivAt v ((z * Complex.I) • pull (speed r m k e) (filled H L) a (v a)) a := by
  have cs := speed_cont r m k e
  have ch : Continuous (filled H L) := (continuous_id.smul continuous_const).add continuous_const
  obtain ⟨f, f0, hf⟩ := Solve.exists_start (A := fun t => (((z * Complex.I) • ((max (speed r m k e (t + α)) δ)⁻¹ • filled H L (t + α)) : W →L[ℂ] W)).restrictScalars ℝ) (fun y => by
    have a : Continuous fun t : ℝ => (max (speed r m k e (t + α)) δ)⁻¹ := ((cs.comp (continuous_id.add continuous_const)).max continuous_const).inv₀ fun t => (lt_max_of_lt_right δ0).ne'
    exact (a.smul ((ch.comp (continuous_id.add continuous_const)).clm_apply continuous_const)).const_smul _) x
  refine ⟨fun a => f (a - α), by simp [f0], fun a ha => ((hf (a - α)).comp_sub_const a α).congr_deriv ?_⟩
  show (z * Complex.I) • ((max (speed r m k e (a - α + α)) δ)⁻¹ • filled H L (a - α + α)) (f (a - α)) = _
  rw [sub_add_cancel, max_eq_left (low a ha), pull]

/-- **In every state of a universe like ours, time comes out.** The universe contains light `r`, matter `m`, curvature `k` and energy of empty space `e`, and between the sizes `α` and `β` it does not stop. Its content are bodies with the inner energy `H` and light with the energy `L`. Then there is a number `C`, the same for all states and for all large `K`, with the following property. Each solution `Ψ` of the equation without time is the sum of two parts. The first one follows Schrödinger's equation while the universe expands, the second one while it contracts, both up to `C / K²` in the square of the norm. -/
theorem every_state (ab : α < β) (α0 : 0 ≤ α) (pos : ∀ a ∈ Icc α β, 0 < friedmann r m k e a) {H L : W →L[ℂ] W} (sH : adjoint H = H) (sL : adjoint L = L) :
    ∃ C K₀ : ℝ, 0 < K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ G : ℝ → W, Timeless K (speed r m k e) (filled H L) α β Ψ G →
      ∃ v w : ℝ → W, v α = growing K (speed r m k e) (phase r m k e α) Ψ G α ∧ w α = shrinking K (speed r m k e) (phase r m k e α) Ψ G α ∧
        (∀ a ∈ Icc α β, HasDerivAt v (-(Complex.I • pull (speed r m k e) (filled H L) a (v a))) a) ∧ (∀ a ∈ Icc α β, HasDerivAt w (Complex.I • pull (speed r m k e) (filled H L) a (w a)) a) ∧
        ∀ a ∈ Icc α β, ‖growing K (speed r m k e) (phase r m k e α) Ψ G a - v a‖ ^ 2 ≤ C / K ^ 2 * weight (growing K (speed r m k e) (phase r m k e α) Ψ G) (shrinking K (speed r m k e) (phase r m k e α) Ψ G) α ∧
          ‖shrinking K (speed r m k e) (phase r m k e α) Ψ G a - w a‖ ^ 2 ≤ C / K ^ 2 * weight (growing K (speed r m k e) (phase r m k e α) Ψ G) (shrinking K (speed r m k e) (phase r m k e α) Ψ G) α := by
  obtain ⟨δ, P, P₂, M, M₁, K₀, δ0, K00, c⟩ := calm ab α0 pos sH sL
  refine ⟨number δ P P₂ M M₁ (speed r m k e α) (β - α) (P / δ * β - P / δ * α), K₀, K00, fun K hK Ψ G o => ?_⟩
  have q := c K hK
  obtain ⟨v, v0, hv⟩ := goes δ0 q.low H L (-1) (growing K (speed r m k e) (phase r m k e α) Ψ G α)
  obtain ⟨w, w0, hw⟩ := goes δ0 q.low H L 1 (shrinking K (speed r m k e) (phase r m k e α) Ψ G α)
  have hv' : ∀ a ∈ Icc α β, HasDerivAt v (-(Complex.I • pull (speed r m k e) (filled H L) a (v a))) a := fun a ha => (hv a ha).congr_deriv (by rw [neg_one_mul, neg_smul])
  have hw' : ∀ a ∈ Icc α β, HasDerivAt w (Complex.I • pull (speed r m k e) (filled H L) a (w a)) a := fun a ha => (hw a ha).congr_deriv (by rw [one_mul])
  exact ⟨v, w, v0, w0, hv', hw', fun a ha => ⟨expands ab q o v0 hv' ha, contracts ab q o w0 hw' ha⟩⟩

/-- **In every state of a universe like ours, a body ages by the time of relativity.** The content is a body at rest with the inner energy `H`. There is a time `τ`, zero at the first size, that grows with the size as Friedmann's equation says. In the expanding part of every solution `Ψ` the body at the size `a` is in the state that Schrödinger's equation gives after the time `τ a`. -/
theorem body_ages (ab : α < β) (α0 : 0 ≤ α) (pos : ∀ a ∈ Icc α β, 0 < friedmann r m k e a) {H : W →L[ℂ] W} (sH : adjoint H = H) :
    ∃ τ : ℝ → ℝ, τ α = 0 ∧ (∀ a ∈ Icc α β, HasDerivAt τ (a / speed r m k e a) a) ∧
      ∃ C K₀ : ℝ, 0 < K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ G : ℝ → W, Timeless K (speed r m k e) (filled H 0) α β Ψ G →
        ∃ φ χ : ℝ → W, φ 0 = growing K (speed r m k e) (phase r m k e α) Ψ G α ∧ χ 0 = shrinking K (speed r m k e) (phase r m k e α) Ψ G α ∧ (∀ t, HasDerivAt φ (-(Complex.I • H (φ t))) t) ∧ (∀ t, HasDerivAt χ (-(Complex.I • H (χ t))) t) ∧
          ∀ a ∈ Icc α β, ‖growing K (speed r m k e) (phase r m k e α) Ψ G a - φ (τ a)‖ ^ 2 ≤ C / K ^ 2 * weight (growing K (speed r m k e) (phase r m k e α) Ψ G) (shrinking K (speed r m k e) (phase r m k e α) Ψ G) α ∧
            ‖shrinking K (speed r m k e) (phase r m k e α) Ψ G a - χ (-τ a)‖ ^ 2 ≤ C / K ^ 2 * weight (growing K (speed r m k e) (phase r m k e α) Ψ G) (shrinking K (speed r m k e) (phase r m k e α) Ψ G) α := by
  obtain ⟨δ, P, P₂, M, M₁, K₀, δ0, K00, c⟩ := calm ab α0 pos sH (L := 0) (map_zero _)
  have low := (c K₀ le_rfl).low
  have cont : Continuous fun s => s / max (speed r m k e s) δ := continuous_id.div ((speed_cont r m k e).max continuous_const) fun t => (lt_max_of_lt_right δ0).ne'
  have cont' : Continuous fun s => 1 / max (speed r m k e s) δ := continuous_const.div ((speed_cont r m k e).max continuous_const) fun t => (lt_max_of_lt_right δ0).ne'
  have dτ : ∀ a ∈ Icc α β, HasDerivAt (fun a => ∫ s in α..a, s / max (speed r m k e s) δ) (a / speed r m k e a) a := fun a ha => by
    have := intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable α a) (cont.stronglyMeasurableAtFilter _ _) cont.continuousAt
    rwa [max_eq_left (low a ha)] at this
  have dη : ∀ a ∈ Icc α β, HasDerivAt (fun a => ∫ s in α..a, 1 / max (speed r m k e s) δ) (1 / speed r m k e a) a := fun a ha => by
    have := intervalIntegral.integral_hasDerivAt_right (cont'.intervalIntegrable α a) (cont'.stronglyMeasurableAtFilter _ _) cont'.continuousAt
    rwa [max_eq_left (low a ha)] at this
  refine ⟨fun a => ∫ s in α..a, s / max (speed r m k e s) δ, intervalIntegral.integral_same, dτ, number δ P P₂ M M₁ (speed r m k e α) (β - α) (P / δ * β - P / δ * α), K₀, K00, fun K hK Ψ G o => ?_⟩
  have q := c K hK
  have sol : ∀ x : W, ∃ φ : ℝ → W, φ 0 = x ∧ ∀ t, HasDerivAt φ (-(Complex.I • H (φ t))) t := fun x =>
    Solve.exists_start (A := fun _ => (-(Complex.I • H) : W →L[ℂ] W).restrictScalars ℝ) (fun _ => continuous_const) x
  obtain ⟨φ, φ0, hφ⟩ := sol (growing K (speed r m k e) (phase r m k e α) Ψ G α)
  obtain ⟨χ, χ0, hχ⟩ := sol (shrinking K (speed r m k e) (phase r m k e α) Ψ G α)
  have st : ∀ φ : ℝ → W, (∀ t, HasDerivAt φ (-(Complex.I • H (φ t))) t) → Story H 0 (fun s _ => φ s) (fun s _ => -(Complex.I • H (φ s))) (fun _ _ => 0) := fun φ hφ =>
    { ages := fun s _ => hφ s
      flies := fun s t => hasDerivAt_const t _
      cont := continuous_const
      law_s := fun _ _ => rfl
      law_t := fun _ _ => by rw [ContinuousLinearMap.zero_apply, smul_zero, neg_zero] }
  refine ⟨φ, χ, φ0, χ0, hφ, hχ, fun a ha => ⟨time_comes_out ab q o dτ dη (st φ hφ) ?_ ha, time_comes_out_too ab q o dτ dη (st χ hχ) ?_ ha⟩⟩
  · show φ (∫ s in α..α, _) = _
    rw [intervalIntegral.integral_same, φ0]
  · show χ (-∫ s in α..α, _) = _
    rw [intervalIntegral.integral_same, neg_zero, χ0]

#print axioms fried_cont
#print axioms speed_cont
#print axioms fried_moves
#print axioms fried₁_moves
#print axioms speed_moves
#print axioms speed₁_moves
#print axioms phase_moves
#print axioms always
#print axioms filled_self
#print axioms calm
#print axioms goes
#print axioms every_state
#print axioms body_ages
end Everyage
