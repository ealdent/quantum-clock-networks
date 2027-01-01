import Fieldwide

/- **The energy of a state from one size of space to the next, with a bound that does not depend on the other matter.**

The setting is that of `Fieldwide`: one size `a` of space, a field at `n` places, a positive potential `V`, and other matter with the energy `E`. The state solves `K⁻² (∑ Ψ_xx - Ψ_aa) = V Ψ + 2 K⁻¹ E Ψ`. `Fieldwide.wide` bounds the whole state with its slopes between two sizes by `L` times the state in a smaller region. There the number `L` was chosen after `E`, and in the proof it grew with the size of `E`.

**What is proved.** In the equation `E` has the factor `K⁻¹`. So for large `K` it is small beside `V`, and `L` can be chosen before `E` (`wide`). `L` depends on the potential `V`, on its lower bound `v`, on the number `C` with `|V_a| ≤ C V`, on the ranges of sizes, on the radii `R₀`, `R₁`, `r₂`, on `P` and `Θ` and on the number of places. It does not depend on `E`, and not on the space `W` of the states of the other matter: the same `L` is right for all of them in one universe of types. Only the least `K` depends on `E`. `closing` is `Fieldheld.closing` with its two numbers chosen before the space `W`. `steady` bounds a function and its steps on a box, and `near` and `firm` put the bounds of `V` and of `E` together for large `K`.

**What this does not show.** How large `K` has to be for a given `E` is not computed; it grows with the size of `E` and of its slopes on the box. So for a fixed `K` the theorem says nothing about other matter with a very large energy. No good value of `L` is given. All limits of `Fieldwide` stay: one size for all places, finitely many places, a positive potential, and the condition on the state at the one size `a₀`. -/
namespace Longwide
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Fieldenergy Fieldslopes Fieldbalance Fieldlocal Fieldheld Strongweak Fieldflow Fieldwide

universe u
variable {n : ℕ}

/-- **From three bounds to the lower bound of the state, with numbers that do not depend on the space of the states.** This is `Fieldheld.closing`. The two numbers `L` and `κ₁` are chosen first and are right for every space `W`. -/
theorem closing {α β m C α' β' r b U Y A : ℝ} (hα : α ≤ α') (w : α' < β') (hβ : β' ≤ β) (m0 : 0 < m) (r0 : 0 ≤ r) (b0 : 0 ≤ b) (U0 : 0 ≤ U) (Y0 : 0 < Y) (A0 : 0 ≤ A) : ∃ L κ₁ : ℝ, 0 ≤ L ∧ 0 < κ₁ ∧
    ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (κ : ℝ) (B B₀ : (Fin (n + 1) → ℝ) → W →L[ℝ] W) (φ : (Fin (n + 1) → ℝ) → W) (φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W), 0 < κ → κ ≤ κ₁ → Firm α β m C B B₀ → Twice φ φ₁ φ₂ →
      (∀ q, q 0 ∈ Icc α β → Holds κ B φ φ₂ 0 q) → (∀ a ∈ Icc α β, ∀ f ∈ disc n r, ∀ u, ⟪u, B (join a f) u⟫_ℝ ≤ b * ‖u‖ ^ 2) → ∀ e : ℝ, 0 ≤ e →
      (∀ a ∈ Icc α β, ∫ f in disc n r, dens κ B φ φ₁ (join a f) ≤ U * e) → (∀ a ∈ Icc α β, e ≤ Y * ∫ f in disc n r, bump r f * dens κ B φ φ₁ (join a f)) →
      (∀ a ∈ Icc α β, ∑ x : Fin n, ∫ f in disc n r, second κ B φ₁ φ₂ x (join a f) ≤ A * e) → e ≤ L * ∫ a in α'..β', ∫ f in disc n r, ‖φ (join a f)‖ ^ 2 := by
  have w0 : 0 < β' - α' := sub_pos.mpr w
  obtain ⟨l, hl⟩ : ∃ l, l = 4 * Y * (r ^ 4 * A) + 1 := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; positivity
  have small : l⁻¹ * (r ^ 4 * A) ≤ Y⁻¹ / 4 := by
    rw [← div_eq_inv_mul, div_le_div_iff₀ l0 (by norm_num), hl, mul_add, mul_one, show Y⁻¹ * (4 * Y * (r ^ 4 * A)) = r ^ 4 * A * 4 by field_simp]
    linarith [inv_pos.mpr Y0]
  obtain ⟨Z₁, h₁⟩ : ∃ Z₁, Z₁ = 4 * r ^ 3 * (n * m⁻¹ + 1) * U := ⟨_, rfl⟩
  obtain ⟨Z₂, h₂⟩ : ∃ Z₂, Z₂ = r ^ 4 * (1 + m⁻¹) * U := ⟨_, rfl⟩
  have z₁ : 0 ≤ Z₁ := by rw [h₁]; positivity
  have z₂ : 0 ≤ Z₂ := by rw [h₂]; positivity
  have μ0 : 0 < min 1 (β' - α') := lt_min one_pos w0
  refine ⟨2 * (r ^ 4 * (n * l + 2 * b)) * Y / (β' - α'), Y⁻¹ * min 1 (β' - α') / (16 * (Z₁ + Z₂ + 1)), by positivity, by positivity, fun W _ _ κ B B₀ φ φ₁ φ₂ κ0 κ1 F t h top e e0 up low sec => ?_⟩
  rw [le_div_iff₀ (by positivity)] at κ1
  have Yi := inv_pos.mpr Y0
  have k₁ : κ * Z₁ ≤ Y⁻¹ / 16 := by
    have := mul_le_mul_of_nonneg_left (min_le_left 1 (β' - α')) Yi.le
    nlinarith [mul_nonneg κ0.le z₂]
  have k₂ : κ * Z₂ ≤ (β' - α') * Y⁻¹ / 16 := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (β' - α')) Yi.le
    nlinarith [mul_nonneg κ0.le z₁]
  have sub : ∀ a ∈ Icc α' β', a ∈ Icc α β := fun a ha => ⟨hα.trans ha.1, ha.2.trans hβ⟩
  have bal : ∀ a ∈ Icc α' β', Y⁻¹ * e * (5 / 8) ≤ (∫ f in disc n r, bump r f * flux₁ κ φ φ₁ φ₂ (join a f)) + r ^ 4 * (n * l + 2 * b) * ∫ f in disc n r, ‖φ (join a f)‖ ^ 2 := fun a ha => by
    have b1 := weighed F κ0 t r0 l0 b0 (sub a ha) (fun f => h _ (sub a ha)) (top a (sub a ha))
    have b2 := mul_le_mul_of_nonneg_left (sec a (sub a ha)) (by positivity : 0 ≤ r ^ 4 * l⁻¹)
    have b3 := mul_le_mul_of_nonneg_right small e0
    have b4 := mul_le_mul_of_nonneg_left (up a (sub a ha)) (by positivity : 0 ≤ κ * (4 * r ^ 3 * (n * m⁻¹ + 1)))
    have b5 := mul_le_mul_of_nonneg_right k₁ e0
    have b6 : Y⁻¹ * e ≤ ∫ f in disc n r, bump r f * dens κ B φ φ₁ (join a f) := (inv_mul_le_iff₀ Y0).mpr (low a (sub a ha))
    rw [h₁] at b5
    linarith [mul_nonneg Yi.le e0]
  have en : ∀ a ∈ Icc α β, |∫ f in disc n r, bump r f * flux κ φ φ₁ (join a f)| ≤ (β' - α') * Y⁻¹ / 16 * e := fun a ha => by
    have s1 := ends (r := r) F κ0 t ha
    have s2 := mul_le_mul_of_nonneg_left (up a ha) (by positivity : 0 ≤ κ * (r ^ 4 * (1 + m⁻¹)))
    have s3 := mul_le_mul_of_nonneg_right k₂ e0
    rw [h₂] at s3
    linarith
  have sum := through t w.le bal (en α' (sub _ ⟨le_rfl, w.le⟩)) (en β' (sub _ ⟨w.le, le_rfl⟩))
  have half : (β' - α') * Y⁻¹ * e ≤ 2 * (r ^ 4 * (n * l + 2 * b)) * ∫ a in α'..β', ∫ f in disc n r, ‖φ (join a f)‖ ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_left half (by positivity : 0 ≤ Y / (β' - α'))
  calc e = Y / (β' - α') * ((β' - α') * Y⁻¹ * e) := by field_simp
    _ ≤ _ := this
    _ = _ := by ring

/-- **A function with a continuous slope is bounded on a box, and so are its steps along the fields.** The sizes are from `α` to `β` and the fields at most `r + 1`. -/
theorem steady {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : (Fin (n + 1) → ℝ) → X} (s : ContDiff ℝ 1 g) (α β : ℝ) {r : ℝ} (r0 : 0 ≤ r) :
    ∃ M b : ℝ, 0 ≤ M ∧ 0 ≤ b ∧ ∀ a ∈ Icc α β, ∀ f ∈ Metric.closedBall (0 : Fin n → ℝ) (r + 1), ‖g (join a f)‖ ≤ b ∧ ∀ (x : Fin n) (h : ℝ), |h| ≤ 1 → ‖g (join a f + h • along x.succ) - g (join a f)‖ ≤ M * |h| := by
  obtain ⟨S, hS⟩ : ∃ S : Set (Fin (n + 1) → ℝ), S = Icc (join α fun _ => -(r + 2)) (join β fun _ => r + 2) := ⟨_, rfl⟩
  have cS : IsCompact S := hS ▸ isCompact_Icc
  have vS : Convex ℝ S := hS ▸ convex_Icc _ _
  have mem : ∀ a ∈ Icc α β, ∀ f ∈ Metric.closedBall (0 : Fin n → ℝ) (r + 2), join a f ∈ S := fun a ha f hf => by
    have := (ball_iff (by linarith) f).mp hf
    rw [hS]
    simp only [mem_Icc, Pi.le_def, Fin.forall_fin_succ, join_zero, join_succ]
    exact ⟨⟨ha.1, fun x => (abs_le.mp (this x)).1⟩, ha.2, fun x => (abs_le.mp (this x)).2⟩
  obtain ⟨m₁, h₁⟩ := cS.exists_bound_of_continuousOn (s.continuous_fderiv le_rfl).continuousOn
  obtain ⟨b₁, l₁⟩ := cS.exists_bound_of_continuousOn s.continuous.continuousOn
  refine ⟨|m₁|, |b₁|, abs_nonneg _, abs_nonneg _, fun a ha f hf => ?_⟩
  have p : join a f ∈ S := mem a ha f (Metric.closedBall_subset_closedBall (by linarith) hf)
  refine ⟨(l₁ _ p).trans (le_abs_self _), fun x h hh => ?_⟩
  have e : ‖h • (along x : Fin n → ℝ)‖ = |h| := by rw [norm_smul, along, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  have p' : join a f + h • along x.succ ∈ S := by
    rw [join_place]
    refine mem a ha _ (mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans ?_))
    rw [e]
    linarith [mem_closedBall_zero_iff.mp hf]
  have e' : ‖(join a f + h • along x.succ) - join a f‖ = |h| := by rw [add_sub_cancel_left, norm_smul, along, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  have d₁ := vS.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun y _ => s.differentiable le_rfl y) h₁ p p'
  rw [e'] at d₁
  exact d₁.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))

section
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **The conditions of the energy estimate, with a rate that comes from the potential alone.** `D` bounds the other matter and `C` the slope of the potential. If `κ = K⁻¹` is so small that `4 κ D ≤ 1`, the rate is `2 C + 1`, whatever `D` is. -/
theorem firm {α β v C D κ : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (T : Tame α β v D V E) (C0 : 0 ≤ C) (D0 : 0 ≤ D) (rate : ∀ q, q 0 ∈ Icc α β → |fderiv ℝ V q (along 0)| ≤ C * V q) (κ0 : 0 < κ) (κ1 : 4 * κ * D ≤ 1) :
    letI := InnerProductSpace.complexToReal (G := W)
    Firm α β (v / 2) (2 * C + 1) (both κ V E) (both₁ κ V E) := by
  letI := InnerProductSpace.complexToReal (G := W)
  have F := T.firm D0 κ0 κ1
  have V0 : ∀ q, q 0 ∈ Icc α β → 0 < V q := fun q hq => T.low.trans_le (T.pos q hq)
  refine ⟨F.low, by positivity, F.cont, F.cont₀, F.slope, F.even, F.pos, fun q hq u => ?_⟩
  show |(⟪u, fderiv ℝ V q (along 0) • u + (2 * κ) • fderiv ℝ E q (along 0) u⟫_ℂ).re| ≤ (2 * C + 1) * (⟪u, V q • u + (2 * κ) • E q u⟫_ℂ).re
  rw [re_both, re_both]
  have h0 : V q / 2 * ‖u‖ ^ 2 ≤ V q * ‖u‖ ^ 2 + 2 * κ * (⟪u, E q u⟫_ℂ).re := by
    have h1 := (abs_le.mp ((re_le (E q) u).trans (mul_le_mul_of_nonneg_right (T.sizeE q hq) (sq_nonneg _)))).1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * κ)
    have h3 := mul_le_mul_of_nonneg_right κ1 (mul_nonneg (V0 q hq).le (sq_nonneg ‖u‖))
    linarith
  have h1 := (re_le (fderiv ℝ E q (along 0)) u).trans (mul_le_mul_of_nonneg_right (T.rateE q hq) (sq_nonneg _))
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * κ)
  have h3 := mul_le_mul_of_nonneg_right κ1 (mul_nonneg (V0 q hq).le (sq_nonneg ‖u‖))
  have h4 := mul_le_mul_of_nonneg_right (rate q hq) (sq_nonneg ‖u‖)
  have h5 := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 2 * C + 1)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (2 * κ), abs_of_nonneg (sq_nonneg ‖u‖), abs_of_pos (by positivity : 0 < 2 * κ)]
  linarith

/-- **The solution and the bounds, in the form of the local estimates, with numbers from the potential alone.** `M` and `b` bound the potential on the box, `M₂` and `b₂` the other matter. If `K` is at least `4 D`, `2 M₂` and `2 b₂`, the bounds of both together are `M + 1` and `b + 1`. -/
theorem near {α β v C D M b M₂ b₂ R₁ K : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (T : Tame α β v D V E) (C0 : 0 ≤ C) (D0 : 0 ≤ D) (rate : ∀ q, q 0 ∈ Icc α β → |fderiv ℝ V q (along 0)| ≤ C * V q)
    (K1 : 1 ≤ K) (K2 : 4 * D ≤ K) (K3 : 2 * M₂ ≤ K) (K4 : 2 * b₂ ≤ K) (R10 : 0 ≤ R₁) (M0 : 0 ≤ M) (b0 : 0 ≤ b)
    (bdV : ∀ a ∈ Icc α β, ∀ f ∈ Metric.closedBall (0 : Fin n → ℝ) (R₁ + 1), ‖V (join a f)‖ ≤ b ∧ ∀ (x : Fin n) (h : ℝ), |h| ≤ 1 → ‖V (join a f + h • along x.succ) - V (join a f)‖ ≤ M * |h|)
    (bdE : ∀ a ∈ Icc α β, ∀ f ∈ Metric.closedBall (0 : Fin n → ℝ) (R₁ + 1), ‖E (join a f)‖ ≤ b₂ ∧ ∀ (x : Fin n) (h : ℝ), |h| ≤ 1 → ‖E (join a f + h • along x.succ) - E (join a f)‖ ≤ M₂ * |h|)
    {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} {Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W} (so : Solves univ K (flat n) 0 0 0 0 V E Ψ Ψ₁ Ψ₂) :
    letI := InnerProductSpace.complexToReal (G := W)
    Near α β (v / 2) (2 * C + 1) K⁻¹ (M + 1) (b + 1) R₁ (both K⁻¹ V E) (both₁ K⁻¹ V E) Ψ Ψ₁ Ψ₂ := by
  letI := InnerProductSpace.complexToReal (G := W)
  have K0 : 0 < K := by linarith
  have κ0 := inv_pos.mpr K0
  have small : 4 * K⁻¹ * D ≤ 1 := by rw [mul_right_comm, ← div_eq_mul_inv, div_le_one K0]; exact K2
  have s₁ : 2 * K⁻¹ * M₂ ≤ 1 := by rw [mul_right_comm, ← div_eq_mul_inv, div_le_one K0]; exact K3
  have s₂ : 2 * K⁻¹ * b₂ ≤ 1 := by rw [mul_right_comm, ← div_eq_mul_inv, div_le_one K0]; exact K4
  have sub : disc n R₁ ⊆ Metric.closedBall 0 (R₁ + 1) := (disc_sub R10).trans (Metric.closedBall_subset_closedBall (by linarith))
  refine ⟨κ0, firm T C0 D0 rate κ0 small, state_twice so, fun q _ => state_holds so q, by positivity, fun x a ha f hf h hh => ?_, fun a ha f hf u => ?_⟩
  · have d₁ := (bdV a ha f (sub hf)).2 x h hh
    have d₂ := (bdE a ha f (sub hf)).2 x h hh
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have s : (both K⁻¹ V E (join a f + h • along x.succ) - both K⁻¹ V E (join a f)) u = (V (join a f + h • along x.succ) - V (join a f)) • u + (2 * K⁻¹) • (E (join a f + h • along x.succ) - E (join a f)) u := by
      rw [ContinuousLinearMap.sub_apply, both_apply, both_apply, ContinuousLinearMap.sub_apply, sub_smul, smul_sub]
      abel
    rw [s]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs (2 * K⁻¹), abs_of_pos (by positivity : 0 < 2 * K⁻¹)]
    have q₁ := mul_le_mul_of_nonneg_right d₁ (norm_nonneg u)
    have q₂ := ((E (join a f + h • along x.succ) - E (join a f)).le_opNorm u).trans (mul_le_mul_of_nonneg_right d₂ (norm_nonneg u))
    have q₃ := mul_le_mul_of_nonneg_left q₂ (by positivity : 0 ≤ 2 * K⁻¹)
    have q₄ := mul_le_mul_of_nonneg_right s₁ (mul_nonneg (abs_nonneg h) (norm_nonneg u))
    linarith
  · have tV : V (join a f) ≤ b := (Real.le_norm_self _).trans (bdV a ha f (sub hf)).1
    have tE := (bdE a ha f (sub hf)).1
    show (⟪u, V (join a f) • u + (2 * K⁻¹) • E (join a f) u⟫_ℂ).re ≤ _
    rw [re_both]
    have q₁ := mul_le_mul_of_nonneg_right tV (sq_nonneg ‖u‖)
    have q₂ := ((le_abs_self _).trans (re_le (E (join a f)) u)).trans (mul_le_mul_of_nonneg_right tE (sq_nonneg ‖u‖))
    have q₃ := mul_le_mul_of_nonneg_left q₂ (by positivity : 0 ≤ 2 * K⁻¹)
    have q₄ := mul_le_mul_of_nonneg_right s₂ (sq_nonneg ‖u‖)
    linarith
end

/-- **The state at every size, for a ball of fields, with a bound that is chosen before the other matter.** This is `Fieldwide.slices` with the order of the choices changed: first `L`, then the space `W` and the energy `E` of the other matter, then the least `K`. -/
theorem slices {α β α' β' a₀ R₀ r₂ R₁ P Θ v C : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} (sV : ContDiff ℝ 1 V) (v0 : 0 < v) (C0 : 0 ≤ C) (rate : ∀ q, q 0 ∈ Icc α β → |fderiv ℝ V q (along 0)| ≤ C * V q) (h₀ : a₀ ∈ Icc α β) (hα : α ≤ α') (w : α' < β') (hβ : β' ≤ β) (R0 : 0 ≤ R₀) (Θ0 : 0 ≤ Θ) (r0 : 0 ≤ r₂)
    (c₁ : R₀ + 2 * (β - α) + 3 ≤ R₁) (c₂ : √n * r₂ + (β - α) + 1 ≤ R₁) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (D : ℝ), Tame α β v D V E → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K →
      ∀ (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W), Solves univ K (flat n) 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ →
      ∀ a ∈ Icc α β, ∫ f in disc n (√n * r₂), full K⁻¹ Ψ Ψ₁ (join a f) ≤ L * ∫ a in α'..β', ∫ f in disc n (R₀ + (β - α) + 1), ‖Ψ (join a f)‖ ^ 2 := by
  have d0 : 0 ≤ β - α := sub_nonneg.mpr (h₀.1.trans h₀.2)
  have R10 : 0 ≤ R₁ := by linarith
  have m0 := half_pos v0
  obtain ⟨M', b', M0', b0', bdV⟩ := steady sV α β R10
  obtain ⟨M, hM⟩ : ∃ M, M = M' + 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = b' + 1 := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp ((2 * C + 1 + 1) * (β - α)) := ⟨_, rfl⟩
  have X0 : 0 < X := hX ▸ Real.exp_pos _
  obtain ⟨G, hG⟩ : ∃ G, G = (1 + b) * Θ := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  obtain ⟨U, hU⟩ : ∃ U, U = X * (R₁ ^ 4 * G) := ⟨_, rfl⟩
  have U0 : 0 ≤ U := by rw [hU]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = R₀ + (β - α) + 1 / 2 := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have e : ρ + 1 / 2 = R₀ + (β - α) + 1 := by rw [hρ]; ring
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 + (v / 2)⁻¹) * (256 * (X * ρ ^ 4)) := ⟨_, rfl⟩
  have Y0 : 0 < Y := by rw [hY]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = X * ((R₁ ^ 4 * (P ^ 2 * (1 + (v / 2)⁻¹) + b) + n * (R₁ ^ 4 * (M ^ 2 * ((v / 2)⁻¹ * (16 * (X * R₁ ^ 4)))))) * G) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨L, κ₁, L0, κ₁0, main⟩ := closing.{u} (n := n) (α := α) (β := β) (C := 2 * C + 1) (r := ρ + 1 / 2) (b := b) hα w hβ m0 (by positivity) b0 U0 Y0 A0
  refine ⟨(1 + (v / 2)⁻¹) * (U * L), by positivity, fun W _ _ _ E D T => ?_⟩
  letI := InnerProductSpace.complexToReal (G := W)
  have D0 := T.grow h₀
  obtain ⟨M₂, b₂, -, -, bdE⟩ := steady T.smoothE α β R10
  refine ⟨max 1 (max (4 * D) (max κ₁⁻¹ (max (2 * M₂) (2 * b₂)))), le_max_left _ _, fun K hK Ψ Ψ₁ Ψ₂ so st a ha => ?_⟩
  have K1 : 1 ≤ K := (le_max_left _ _).trans hK
  have hK' := (le_max_right _ _).trans hK
  have K2 : 4 * D ≤ K := (le_max_left _ _).trans hK'
  have hK'' := (le_max_right _ _).trans hK'
  have K3 : κ₁⁻¹ ≤ K := (le_max_left _ _).trans hK''
  have K4 : 2 * M₂ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK''
  have K5 : 2 * b₂ ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK''
  have g : Near α β (v / 2) (2 * C + 1) K⁻¹ M b R₁ (both K⁻¹ V E) (both₁ K⁻¹ V E) Ψ Ψ₁ Ψ₂ := by
    rw [hM, hb]
    exact near T C0 D0 rate K1 K2 K4 K5 R10 M0' b0' bdV bdE so
  obtain ⟨e₀, he⟩ : ∃ e₀, e₀ = ∫ f in disc n R₀, full K⁻¹ Ψ Ψ₁ (join a₀ f) := ⟨_, rfl⟩
  have e0 : 0 ≤ e₀ := by rw [he]; exact integral_nonneg fun f => by unfold full; positivity
  have s1 : ∫ f in disc n R₁, dens K⁻¹ (both K⁻¹ V E) Ψ Ψ₁ (join a₀ f) ≤ G * e₀ := by
    have := (g.start h₀).trans (mul_le_mul_of_nonneg_left (show ∫ f in disc n R₁, full K⁻¹ Ψ Ψ₁ (join a₀ f) ≤ Θ * e₀ by rw [he]; exact st.bulk) (by positivity))
    rwa [← mul_assoc, ← hG] at this
  have up : ∀ s, 0 ≤ s → s + (β - α) + 1 ≤ R₁ → ∀ a ∈ Icc α β, ∫ f in disc n s, dens K⁻¹ (both K⁻¹ V E) Ψ Ψ₁ (join a f) ≤ U * e₀ := fun s s0 le a ha => by
    have := (g.up h₀ ha s0 le).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s1 (by positivity)) (Real.exp_pos _).le)
    rw [← hX] at this
    rw [hU]
    linarith
  have low : ∀ a ∈ Icc α β, e₀ ≤ Y * ∫ f in disc n (ρ + 1 / 2), bump (ρ + 1 / 2) f * dens K⁻¹ (both K⁻¹ V E) Ψ Ψ₁ (join a f) := fun a ha => by
    have := g.keeps h₀ ha R0 hρ.ge
    rwa [← he, ← hX, ← hY] at this
  have mom : ∑ x : Fin n, ∫ f in disc n R₁, K⁻¹ ^ 4 * ∑ i, ‖Ψ₂ i x.succ (join a₀ f)‖ ^ 2 ≤ P ^ 2 * ∫ f in disc n R₁, full K⁻¹ Ψ Ψ₁ (join a₀ f) := by
    refine st.momenta.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg P))
    exact more_fields (disc_compact R₁) (disc_mono R0 (by linarith)) a₀ (full K⁻¹ Ψ Ψ₁) (full_cont g.twice.cont g.twice.cont₁) (full_pos _ _ _)
  have sec : ∀ a ∈ Icc α β, ∑ x : Fin n, ∫ f in disc n (ρ + 1 / 2), second K⁻¹ (both K⁻¹ V E) Ψ₁ Ψ₂ x (join a f) ≤ A * e₀ := fun a ha => by
    have := (g.seconds h₀ ha (r := ρ + 1 / 2) (by positivity) (by rw [e]; linarith) mom).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s1 (by positivity)) (Real.exp_pos _).le)
    rw [← hX] at this
    rw [hA]
    linarith
  have sub : disc n (ρ + 1 / 2) ⊆ disc n R₁ := disc_mono (by positivity) (by rw [e]; linarith)
  have last := main W K⁻¹ _ _ Ψ Ψ₁ Ψ₂ g.pos (inv_le_of_inv_le₀ κ₁0 K3) g.firm g.twice g.holds (fun a ha f hf => g.top a ha f (sub hf)) e₀ e0 (up _ (by positivity) (by rw [e]; linarith)) low sec
  rw [e] at last
  have f1 := full_le (κ := K⁻¹) g.firm g.twice (disc_compact (n := n) (√n * r₂)) ha
  refine (f1.trans (mul_le_mul_of_nonneg_left ((up _ (by positivity) c₂ a ha).trans (mul_le_mul_of_nonneg_left last U0)) (by positivity))).trans_eq ?_
  ring

/-- **The energy of a state from one size of space to the next, with a bound that does not depend on the other matter.** There is one size and there are `n` field values that act on each other through a potential `V` that is at least `v > 0` and whose slope in the size is at most `C V`. Then there is a number `L` for which the following is true for every space `W` of states of other matter and every energy `E` of it that is bounded by some multiple `D` of `V` (`Fieldflow.Tame`): for all `K` from some `K₀` on, all of a state between the sizes `α` and `β` for fields up to `r₂`, with its slopes, is at most `L` times the state between the sizes `α'` and `β'` for fields up to `R₀ + (β - α) + 1`. The state has to meet `Fieldwide.Bounded` at the one size `a₀`. `L` does not depend on `W`, `E`, `D`, `K` or the state; `K₀` depends on `E`. -/
theorem wide {α β α' β' a₀ R₀ r₂ R₁ P Θ v C : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} (sV : ContDiff ℝ 1 V) (v0 : 0 < v) (C0 : 0 ≤ C) (rate : ∀ q, q 0 ∈ Icc α β → |fderiv ℝ V q (along 0)| ≤ C * V q) (h₀ : a₀ ∈ Icc α β) (hα : α ≤ α') (w : α' < β') (hβ : β' ≤ β) (R0 : 0 ≤ R₀)
    (hr : R₀ + (β - α) + 1 ≤ r₂) (hR : √n * (r₂ + 1) + (β - α) + 1 ≤ R₁) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (D : ℝ), Tame α β v D V E → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K →
      ∀ (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W), Solves univ K (flat n) 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ →
      ∫ q in box n α β r₂, (‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) ≤ L * ∫ q in box n α' β' (R₀ + (β - α) + 1), ‖Ψ q‖ ^ 2 := by
  have d0 : 0 ≤ β - α := sub_nonneg.mpr (h₀.1.trans h₀.2)
  have rr : 0 ≤ R₀ + (β - α) + 1 := by positivity
  have r0 : 0 ≤ r₂ := rr.trans hr
  obtain ⟨R, c₁, c₂, same⟩ : ∃ R, R₀ + 2 * (β - α) + 3 ≤ R ∧ √n * r₂ + (β - α) + 1 ≤ R ∧ disc n R = disc n R₁ := by
    rcases Nat.eq_zero_or_pos n with n0 | n0
    · exact ⟨max (R₀ + 2 * (β - α) + 3) (√n * r₂ + (β - α) + 1), le_max_left _ _, le_max_right _ _, by rw [disc_none n0, disc_none n0]⟩
    · have n1 : 1 ≤ √n := Real.one_le_sqrt.mpr (by exact_mod_cast n0)
      have := mul_le_mul_of_nonneg_right n1 (by positivity : 0 ≤ r₂ + 1)
      exact ⟨R₁, by linarith, by linarith [Real.sqrt_nonneg n], rfl⟩
  obtain ⟨L, L0, main⟩ := slices.{u} (P := P) sV v0 C0 rate h₀ hα w hβ R0 (abs_nonneg Θ) r0 c₁ c₂
  refine ⟨(β - α) * L, by positivity, fun W _ _ _ E D T => ?_⟩
  obtain ⟨K₀, K01, main⟩ := main W E D T
  refine ⟨K₀, K01, fun K hK Ψ Ψ₁ Ψ₂ so st => ?_⟩
  have st' : Bounded K a₀ R₀ R P |Θ| Ψ Ψ₁ Ψ₂ := by
    have := st.more (le_abs_self Θ)
    exact ⟨by rw [same]; exact this.bulk, by rw [same]; exact this.momenta⟩
  have each := main K hK Ψ Ψ₁ Ψ₂ so st'
  have cΨ : Continuous Ψ := continuousOn_univ.mp so.cont
  have cΨ₁ : ∀ i, Continuous (Ψ₁ i) := fun i => continuousOn_univ.mp (so.cont₁ i)
  have cf : Continuous (full K⁻¹ Ψ Ψ₁) := full_cont cΨ cΨ₁
  have cn : Continuous fun q => ‖Ψ q‖ ^ 2 := cΨ.norm.pow 2
  have sh : ∀ q, ‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 = full K⁻¹ Ψ Ψ₁ q := fun q => by
    simp only [full, norm_smul, mul_pow, ← Finset.mul_sum, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
    ring
  simp only [sh]
  rw [box_sum r0 cf, box_sum rr cn]
  have right : ∫ a in α'..β', ∫ f in disc n (R₀ + (β - α) + 1), ‖Ψ (join a f)‖ ^ 2 ≤ ∫ a in Icc α' β', ∫ f in Metric.closedBall 0 (R₀ + (β - α) + 1), ‖Ψ (join a f)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le w.le, ← integral_Icc_eq_integral_Ioc]
    have i₁ : IntegrableOn (fun a => ∫ f in disc n (R₀ + (β - α) + 1), ‖Ψ (join a f)‖ ^ 2) (Icc α' β') := (slice_cont (disc_compact _) cn).continuousOn.integrableOn_compact isCompact_Icc
    have i₂ : IntegrableOn (fun a => ∫ f in Metric.closedBall 0 (R₀ + (β - α) + 1), ‖Ψ (join a f)‖ ^ 2) (Icc α' β') := (slice_cont (isCompact_closedBall 0 _) cn).continuousOn.integrableOn_compact isCompact_Icc
    exact integral_mono i₁ i₂ fun a => more_fields (isCompact_closedBall 0 _) (disc_sub rr) a (fun q => ‖Ψ q‖ ^ 2) cn fun q => sq_nonneg _
  have left : ∀ a ∈ Icc α β, ∫ f in Metric.closedBall 0 r₂, full K⁻¹ Ψ Ψ₁ (join a f) ≤ L * ∫ a in α'..β', ∫ f in disc n (R₀ + (β - α) + 1), ‖Ψ (join a f)‖ ^ 2 := fun a ha =>
    (more_fields (disc_compact _) (box_disc r0) a (full K⁻¹ Ψ Ψ₁) cf (full_pos _ _ _)).trans (each a ha)
  have i₁ : IntegrableOn (fun a => ∫ f in Metric.closedBall 0 r₂, full K⁻¹ Ψ Ψ₁ (join a f)) (Icc α β) := (slice_cont (isCompact_closedBall 0 r₂) cf).continuousOn.integrableOn_compact isCompact_Icc
  have i₂ : IntegrableOn (fun _ : ℝ => L * ∫ a in α'..β', ∫ f in disc n (R₀ + (β - α) + 1), ‖Ψ (join a f)‖ ^ 2) (Icc α β) := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have le := setIntegral_mono_on i₁ i₂ measurableSet_Icc left
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal d0, ← mul_assoc] at le
  exact le.trans (mul_le_mul_of_nonneg_left right (by positivity))

#print axioms closing
#print axioms steady
#print axioms firm
#print axioms near
#print axioms slices
#print axioms wide

end Longwide
