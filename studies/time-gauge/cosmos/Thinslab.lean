import Nearstarts
import Longwide

/- **A thin slab of sizes, with numbers that do not depend on the other matter.**

The state and its slope are given at the size `a₀`, and `amount` is what there is at this size. `Nearsize.slab` bounds the state in the slab of sizes within `d` of `a₀` from below and from above, by `d` times this amount. There the numbers were chosen after the energy `E` of the other matter.

**What is proved.**
1. `closing`, `thin`: `Soonafter.closing_thin` and `Soonafter.thin` with their numbers chosen before the space `W` and the energy `E` of the other matter. In the equation `E` has the factor `K⁻¹`, so for large `K` it is small beside the potential. Only the least `K` depends on it. This is the way of `Longwide`.
2. `slab`: so the lower bound `d e / L` and the upper bound `U d e` for the slab have the same numbers `L` and `U` for all other matter. The upper bound here is for the state together with its slopes.
3. `unseen`: what a question `Z` sees in the slab is at most `A ‖Z‖² d³ e`, if it sees nothing at the size `a₀`.

**What this does not show.** The number `A` in `unseen` does depend on the energy of the other matter, and it has to. `Z Ψ` is zero at the size `a₀` and is then driven by `2 K⁻¹ Z E Ψ`. Along a history this is a change at the rate `‖Z E‖` in the time of the history, without a small factor. For a clock `‖E‖` is its frequency times its number of levels: a fine clock has moved on after a short way from `a₀`. So how thin the slab has to be for a given error can only be chosen after the clock. All limits of `Nearsize` stay. -/
namespace Thinslab
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Fieldenergy Fieldslopes Fieldbalance Fieldlocal Fieldheld Strongweak Fieldflow Fieldwide Longwide

universe u
variable {n : ℕ}

/-- **From three bounds to the lower bound of the state, for a slab of any thickness.** This is `Soonafter.closing_thin`. The number `L` is right for every slab and for every space `W`, and `κ₁` is right for every `W`. -/
theorem closing {α β m C r b U Y A : ℝ} (m0 : 0 < m) (r0 : 0 ≤ r) (b0 : 0 ≤ b) (U0 : 0 ≤ U) (Y0 : 0 < Y) (A0 : 0 ≤ A) : ∃ L : ℝ, 0 ≤ L ∧ ∀ α' β' : ℝ, α ≤ α' → α' < β' → β' ≤ β → ∃ κ₁ : ℝ, 0 < κ₁ ∧
    ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (κ : ℝ) (B B₀ : (Fin (n + 1) → ℝ) → W →L[ℝ] W) (φ : (Fin (n + 1) → ℝ) → W) (φ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (φ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W), 0 < κ → κ ≤ κ₁ → Firm α β m C B B₀ → Twice φ φ₁ φ₂ →
      (∀ q, q 0 ∈ Icc α β → Holds κ B φ φ₂ 0 q) → (∀ a ∈ Icc α β, ∀ f ∈ disc n r, ∀ u, ⟪u, B (join a f) u⟫_ℝ ≤ b * ‖u‖ ^ 2) → ∀ e : ℝ, 0 ≤ e →
      (∀ a ∈ Icc α β, ∫ f in disc n r, dens κ B φ φ₁ (join a f) ≤ U * e) → (∀ a ∈ Icc α β, e ≤ Y * ∫ f in disc n r, bump r f * dens κ B φ φ₁ (join a f)) →
      (∀ a ∈ Icc α β, ∑ x : Fin n, ∫ f in disc n r, second κ B φ₁ φ₂ x (join a f) ≤ A * e) → (β' - α') * e ≤ L * ∫ a in α'..β', ∫ f in disc n r, ‖φ (join a f)‖ ^ 2 := by
  obtain ⟨l, hl⟩ : ∃ l, l = 4 * Y * (r ^ 4 * A) + 1 := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; positivity
  have small : l⁻¹ * (r ^ 4 * A) ≤ Y⁻¹ / 4 := by
    rw [← div_eq_inv_mul, div_le_div_iff₀ l0 (by norm_num), hl, mul_add, mul_one, show Y⁻¹ * (4 * Y * (r ^ 4 * A)) = r ^ 4 * A * 4 by field_simp]
    linarith [inv_pos.mpr Y0]
  obtain ⟨Z₁, h₁⟩ : ∃ Z₁, Z₁ = 4 * r ^ 3 * (n * m⁻¹ + 1) * U := ⟨_, rfl⟩
  obtain ⟨Z₂, h₂⟩ : ∃ Z₂, Z₂ = r ^ 4 * (1 + m⁻¹) * U := ⟨_, rfl⟩
  have z₁ : 0 ≤ Z₁ := by rw [h₁]; positivity
  have z₂ : 0 ≤ Z₂ := by rw [h₂]; positivity
  refine ⟨2 * (r ^ 4 * (n * l + 2 * b)) * Y, by positivity, fun α' β' hα w hβ => ?_⟩
  have w0 : 0 < β' - α' := sub_pos.mpr w
  have μ0 : 0 < min 1 (β' - α') := lt_min one_pos w0
  refine ⟨Y⁻¹ * min 1 (β' - α') / (16 * (Z₁ + Z₂ + 1)), by positivity, fun W _ _ κ B B₀ φ φ₁ φ₂ κ0 κ1 F t h top e e0 up low sec => ?_⟩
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
  have := mul_le_mul_of_nonneg_left half Y0.le
  calc (β' - α') * e = Y * ((β' - α') * Y⁻¹ * e) := by field_simp
    _ ≤ _ := this
    _ = _ := by ring

/-- **The state in a thin slab of sizes, with numbers that are chosen before the other matter.** This is `Soonafter.thin` with the order of the choices changed: first `L` and `U'`, then the space `W` and the energy `E` of the other matter, then the slab, then the least `K`. Let `e` be the state with its slopes at the size `a₀` below the field `R₀`. Between any two sizes `α'` and `β'` of the range there is at least `(β' - α') e / L` of the state. At each size there is at most `U' e` of the state with its slopes in the ball with the radius `√n r₂`. -/
theorem thin {α β a₀ R₀ r₂ R₁ P Θ v C : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} (sV : ContDiff ℝ 1 V) (v0 : 0 < v) (C0 : 0 ≤ C) (rate : ∀ q, q 0 ∈ Icc α β → |fderiv ℝ V q (along 0)| ≤ C * V q) (h₀ : a₀ ∈ Icc α β) (R0 : 0 ≤ R₀) (Θ0 : 0 ≤ Θ) (r0 : 0 ≤ r₂)
    (c₁ : R₀ + 2 * (β - α) + 3 ≤ R₁) (c₂ : √n * r₂ + (β - α) + 1 ≤ R₁) :
    ∃ L U' : ℝ, 0 ≤ L ∧ 0 ≤ U' ∧ ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (D : ℝ), Tame α β v D V E → ∀ α' β' : ℝ, α ≤ α' → α' < β' → β' ≤ β → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K →
      ∀ (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W), Solves univ K (flat n) 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ →
      (β' - α') * ∫ f in disc n R₀, full K⁻¹ Ψ Ψ₁ (join a₀ f) ≤ L * ∫ a in α'..β', ∫ f in disc n (R₀ + (β - α) + 1), ‖Ψ (join a f)‖ ^ 2 ∧
      ∀ a ∈ Icc α β, ∫ f in disc n (√n * r₂), full K⁻¹ Ψ Ψ₁ (join a f) ≤ U' * ∫ f in disc n R₀, full K⁻¹ Ψ Ψ₁ (join a₀ f) := by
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
  obtain ⟨L, L0, main⟩ := closing.{u} (n := n) (α := α) (β := β) (C := 2 * C + 1) (r := ρ + 1 / 2) (b := b) m0 (by positivity) b0 U0 Y0 A0
  refine ⟨L, (1 + (v / 2)⁻¹) * U, L0, by positivity, fun W _ _ _ E D T α' β' hα w hβ => ?_⟩
  obtain ⟨κ₁, κ₁0, main⟩ := main α' β' hα w hβ
  letI := InnerProductSpace.complexToReal (G := W)
  have D0 := T.grow h₀
  obtain ⟨M₂, b₂, -, -, bdE⟩ := steady T.smoothE α β R10
  refine ⟨max 1 (max (4 * D) (max κ₁⁻¹ (max (2 * M₂) (2 * b₂)))), le_max_left _ _, fun K hK Ψ Ψ₁ Ψ₂ so st => ?_⟩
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
  rw [he] at last up
  refine ⟨last, fun a ha => ?_⟩
  refine ((full_le (κ := K⁻¹) g.firm g.twice (disc_compact (n := n) (√n * r₂)) ha).trans (mul_le_mul_of_nonneg_left (up _ (by positivity) c₂ a ha) (by positivity))).trans_eq ?_
  ring

/-! ### The slab around the size at which the start is given -/

section
open Nearsize

/-- **The slab of sizes within `d` of `a₀`, with numbers that are chosen before the other matter.** Let `e` be the amount of the state at the size `a₀` below the field `R₀` (`Nearsize.amount`). For `K` large enough for `d` and for `E`:
1. the slab contains at least `d e / L` of the state, with fields of at most `r`;
2. all sizes from `α` to `β` together contain at most `U e` of the state with its slopes, and the slab at most `U d e`, with fields of at most `r₂`;
3. at each size there is at most `U e` of the state in the ball of fields with the radius `√n r₂ + 3`.
`L` and `U` do not depend on the space `W`, on `E`, on `d`, on `K` or on the state. -/
theorem slab {α β v C a₀ R₀ R₁ r r₂ : ℝ} (P Θ : ℝ) {V : (Fin (n + 1) → ℝ) → ℝ} (sV : ContDiff ℝ 1 V) (v0 : 0 < v) (C0 : 0 ≤ C) (rate : ∀ q, q 0 ∈ Icc α β → |fderiv ℝ V q (along 0)| ≤ C * V q) (h₀ : a₀ ∈ Ioo α β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1) (hr₂ : r ≤ r₂) (hR : R₀ + 2 * (β - α) + 3 + √n * (r₂ + 3) ≤ R₁) :
    ∃ L U : ℝ, 0 < L ∧ 0 ≤ U ∧ ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (D : ℝ), Tame α β v D V E → ∀ d, 0 < d → α ≤ a₀ - d → a₀ + d ≤ β → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves univ K Everyfield.metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ →
      d * amount K a₀ R₀ Ψ Ψ₁ ≤ L * ∫ q in Everyfield.box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ∧
      ∫ q in Everyfield.box α β r₂, full K⁻¹ Ψ Ψ₁ q ≤ U * amount K a₀ R₀ Ψ Ψ₁ ∧
      ∫ q in Everyfield.box (a₀ - d) (a₀ + d) r₂, full K⁻¹ Ψ Ψ₁ q ≤ U * (d * amount K a₀ R₀ Ψ Ψ₁) ∧
      ∀ c ∈ Icc α β, ∫ f in disc n (√n * r₂ + 3), ‖Ψ (join c f)‖ ^ 2 ≤ U * amount K a₀ R₀ Ψ Ψ₁ := by
  have h₀' := Ioo_subset_Icc_self h₀
  have D0 : 0 < β - α := by linarith [h₀.1, h₀.2]
  have r20 : 0 ≤ r₂ := by rw [hr] at hr₂; linarith
  have rn : 0 ≤ √n * (r₂ + 3) := by positivity
  obtain ⟨L, U, L0, U0, thin⟩ := thin.{u} (P := P) (R₁ := R₁) sV v0 C0 rate h₀' R0 (abs_nonneg Θ) (by linarith : 0 ≤ r₂ + 3) (by linarith) (by linarith)
  refine ⟨L + 1, (β - α + 2) * U, by positivity, by positivity, fun W _ _ _ E D T d d0 hα hβ => ?_⟩
  obtain ⟨K₀, K01, thin⟩ := thin W E D T (a₀ - d) (a₀ + d) hα (by linarith) hβ
  refine ⟨K₀, K01, fun K hK Ψ Ψ₁ Ψ₂ so st => ?_⟩
  obtain ⟨low, up⟩ := thin K hK Ψ Ψ₁ Ψ₂ so (st.more (le_abs_self Θ))
  have cΨ : Continuous Ψ := continuousOn_univ.mp so.cont
  have cΨ₁ : ∀ i, Continuous (Ψ₁ i) := fun i => continuousOn_univ.mp (so.cont₁ i)
  have cn : Continuous fun q => ‖Ψ q‖ ^ 2 := cΨ.norm.pow 2
  have cf : Continuous (full K⁻¹ Ψ Ψ₁) := (continuous_const.mul (continuous_finset_sum _ fun i _ => (cΨ₁ i).norm.pow 2)).add cn
  have f0 : ∀ q, 0 ≤ full K⁻¹ Ψ Ψ₁ q := full_pos K⁻¹ Ψ Ψ₁
  have e0 := amount_nonneg K a₀ R₀ Ψ Ψ₁
  obtain ⟨e, he⟩ : ∃ e, e = amount K a₀ R₀ Ψ Ψ₁ := ⟨_, rfl⟩
  have he' : ∫ f in disc n R₀, full K⁻¹ Ψ Ψ₁ (join a₀ f) = e := he.symm
  rw [he'] at low up
  rw [← he] at e0 ⊢
  have big : ∀ c ∈ Icc α β, ∫ f in disc n (√n * r₂ + 3), full K⁻¹ Ψ Ψ₁ (join c f) ≤ U * e := fun c hc =>
    (more_fields (disc_compact _) (disc_room r20 (by norm_num)) c _ cf f0).trans (up c hc)
  have mid : ∀ c ∈ Icc α β, ∫ f in disc n (√n * r₂), full K⁻¹ Ψ Ψ₁ (join c f) ≤ U * e := fun c hc =>
    (more_fields (disc_compact _) (disc_mono (by positivity) (by linarith)) c _ cf f0).trans (big c hc)
  have sub : ∀ c ∈ Icc (a₀ - d) (a₀ + d), c ∈ Icc α β := fun c hc => ⟨hα.trans hc.1, hc.2.trans hβ⟩
  have Ue := mul_nonneg U0 e0
  have len : a₀ + d - (a₀ - d) = 2 * d := by ring
  refine ⟨?_, ?_, ?_, fun c hc => ?_⟩
  · have b := box_low (by linarith : a₀ - d ≤ a₀ + d) (by rw [hr]; linarith : 0 ≤ r) cn fun _ => sq_nonneg _
    rw [len, ← hr] at low
    have i0 : 0 ≤ ∫ q in Everyfield.box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have := low.trans (mul_le_mul_of_nonneg_left b L0)
    nlinarith [mul_nonneg d0.le e0]
  · have := box_up (by linarith : α ≤ β) r20 cf f0 mid
    linarith
  · have := box_up (by linarith : a₀ - d ≤ a₀ + d) r20 cf f0 fun c hc => mid c (sub c hc)
    rw [len] at this
    nlinarith [mul_nonneg D0.le (mul_nonneg d0.le Ue)]
  · have le : ∫ f in disc n (√n * r₂ + 3), ‖Ψ (join c f)‖ ^ 2 ≤ ∫ f in disc n (√n * r₂ + 3), full K⁻¹ Ψ Ψ₁ (join c f) :=
      integral_mono (adds (disc_compact _) c (g := fun q => ‖Ψ q‖ ^ 2) cn) (adds (disc_compact _) c cf) fun f => le_add_of_nonneg_left (by positivity)
    have := le.trans (big c hc)
    nlinarith [mul_nonneg D0.le Ue]

/-- **What is not there at the size `a₀` is hardly there in the slab.** If a question `Z` sees nothing in the state and in its slope at the size `a₀`, and `X` bounds the state at each size of the slab, then `Z` sees at most `A ‖Z‖² d³ X` in the slab. The number `A` depends on the energy `E` of the other matter. -/
theorem unseen {W W' : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] {α β v D r₂ : ℝ} {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} (T : Tame α β v D V E) (D0 : 0 ≤ D) (r0 : 0 ≤ r₂) :
    ∃ A K₀ : ℝ, 0 ≤ A ∧ 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves univ K Everyfield.metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → ∀ a₀ d : ℝ, 0 < d → d ≤ 1 → α ≤ a₀ - d → a₀ + d ≤ β → ∀ X, (∀ c ∈ Icc α β, ∫ f in disc n (√n * r₂ + 3), ‖Ψ (join c f)‖ ^ 2 ≤ X) →
      ∀ Z : W →L[ℂ] W', (∀ f, Z (Ψ (join a₀ f)) = 0 ∧ Z (Ψ₁ 0 (join a₀ f)) = 0) → ∫ q in Everyfield.box (a₀ - d) (a₀ + d) r₂, ‖Z (Ψ q)‖ ^ 2 ≤ A * ‖Z‖ ^ 2 * (d ^ 3 * X) := by
  obtain ⟨A, K₁, A0, K11, hardly⟩ := Soonafter.hardly (W' := W') T D0 (by positivity : 0 ≤ √n * r₂)
  refine ⟨2 * A, K₁, by positivity, K11, fun K hK Ψ Ψ₁ Ψ₂ so a₀ d d0 d1 hα hβ X hX Z zero => ?_⟩
  have cΨ : Continuous Ψ := continuousOn_univ.mp so.cont
  have h := hardly K hK Ψ Ψ₁ Ψ₂ so a₀ d d0 d1 hα hβ Z zero X fun b hb => hX b ⟨hα.trans hb.1, hb.2.trans hβ⟩
  have := box_up (by linarith : a₀ - d ≤ a₀ + d) r0 (g := fun q => ‖Z (Ψ q)‖ ^ 2) (by fun_prop) (fun _ => sq_nonneg _) h
  refine this.trans (le_of_eq (by ring))
end

#print axioms closing
#print axioms thin
#print axioms slab
#print axioms unseen
end Thinslab
