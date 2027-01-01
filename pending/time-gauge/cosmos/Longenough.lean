import Longway
import Longwide
import Anystart

/- **The histories last a time that does not depend on the other matter.**

The universe is the one of `Likeours.time_in_every_state` and `Anystart.every_start_tells_time`: one size, fields at `n` places, and any other matter with the energy `h a` at the size `exp a`. The state obeys `K⁻² (-Ψ_aa + ∑ Ψ_xx) = V Ψ + 2 K⁻¹ E Ψ`. Those theorems give a time `t₀ > 0` for which every good history lasts, but `t₀` was chosen after `h`. So they did not exclude that `t₀` gets smaller when the other matter has more energy, for example a clock with a high frequency.

**What is proved.** `t₀` can be chosen before the other matter. In the equation the energy of the other matter has the factor `K⁻¹`, and for large `K` it enters neither the estimate of the state (`Longwide.wide`) nor the bound for the momenta of the good starts (`Longway.follow`). `every_state` and `every_state_at_rest` have this order of the choices: the potential and the ranges, then the room `R`, then two numbers about packets, then the part `c₀`, then `δ` and `ε`, then `t₀`, then the space `W` of the other matter, its energy, the step `τ`, the packets, `η`, and the least `K`. `time_before_content` is `Likeours.time_in_every_state` with `t₀` before `h`, for a fixed space `W`, and `start_before_content` is `Anystart.every_start_tells_time` with `t₀` before `h`: for a given start `S`, `φ`, `φ₁` at one size, the same `R`, `c₀` and `t₀` are right for every energy `h` of the other matter. The histories themselves do not depend on `h` (`Longway.same_histories`).

**What this does not show.** How large `K` has to be depends on `h`: the more energy the other matter has, the larger `K` has to be, that is the further the energies have to be below the Planck energy. In `time_before_content` and `start_before_content` the space `W` is fixed before `t₀`; `Longclock` removes this for clocks with any number of levels. The packets `q p M c A` are chosen after `h`, though the histories are the same. All limits of `Likeours` and `Anystart` stay: one size, a range of sizes in which the potential is positive, a bounded region of fields, and the starts are counted with the weight of the packets. -/
namespace Longenough
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anyevolution Anypart Manystarts Manytones Mostof Mostgood Everyfield Allthrough Likeours Fieldlocal Fieldexists Fieldwaves
open Fieldenergy (join join_place join_cont)

universe u
variable {n : ℕ}

/-- **Every state contains time, and the least time of the good histories is chosen before the other matter.** This is `Allthrough.every_state` with the order of the choices changed. The potential `V` is at least `v > 0` between the sizes `α` and `β` and its slope in the size is at most `C V` there. The room `R` is chosen first; `c₁` and `C'` are numbers about packets (`Longway.Missed`, `Longway.Fast`). The part `c₀` and the time `t₀` are chosen before the space `W` of the other matter and its energy `E`; `E` can be any energy with a bound `D` (`Fieldflow.Tame`). -/
theorem every_state {V N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (many : 3 * (n + 1) ≤ 2 * m) (sV : ContDiff ℝ (m + 3 : ℕ) V) (sN : ContDiff ℝ (m + 3 : ℕ) N)
    {α α₁ α₂ β₂ β₁ β v C v' C₁ C₂ a₀ R₀ R₁ r : ℝ} (P Θ : ℝ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (w : α₂ < β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (v0 : 0 < v) (C0 : 0 ≤ C) (rate : ∀ q : Fin (n + 1) → ℝ, q 0 ∈ Icc α β → |fderiv ℝ V q (along 0)| ≤ C * V q)
    (tame : Fieldhistories.Tame V N α₁ β₁ v' C₁ C₂) (v0' : 0 < v') (h₀ : a₀ ∈ Icc α β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1) (hR : √n * (R₀ + 2 * (β - α) + 5) + (β - α) + 1 ≤ R₁)
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R, 0 < R ∧ ∀ c₁ C' : ℝ, 0 < c₁ → 0 ≤ C' → ∃ c₀, 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → C₂ * δ < v' → 0 < ε → ∃ t₀, 0 < t₀ ∧ ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (K₁ : ℝ), Longway.Missed W M₀ R c₁ K₁ → Longway.Fast W M₀ R C' →
      ∀ (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W), ContDiff ℝ (m + 1 : ℕ) E → (∀ q u v, ⟪E q u, v⟫_ℂ = ⟪u, E q v⟫_ℂ) → ∀ D : ℝ, Fieldflow.Tame α β v D V E →
      ∀ τ, 0 < τ → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ → ∀ s₀ k₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, Throughout V E N α β α₁ β₁ t₀ (box α₂ β₂ (r + 1)) M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) ∧ c₀ / (1 + ε) * ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
        ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ¬Throughout V E N α β α₁ β₁ t₀ (box α₂ β₂ (r + 1)) M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) := by
  have D0 : 0 < β - α := by linarith
  obtain ⟨α₃, hα₃⟩ : ∃ α₃, α₃ = (2 * α₂ + β₂) / 3 := ⟨_, rfl⟩
  obtain ⟨β₃, hβ₃⟩ : ∃ β₃, β₃ = (α₂ + 2 * β₂) / 3 := ⟨_, rfl⟩
  have a₃ : α₂ < α₃ := by linarith
  have b₃ : β₃ < β₂ := by linarith
  have w₃ : α₃ < β₃ := by linarith
  obtain ⟨L, L0, near⟩ := Longwide.wide (P := P) (Θ := Θ) (a₀ := a₀) (r₂ := R₀ + 2 * (β - α) + 4) (R₁ := R₁) (sV.of_le (by norm_cast; omega)) v0 C0 rate h₀ ((a₁.trans a₂).trans a₃).le w₃ ((b₃.trans b₂).trans b₁).le R0 (by linarith) (le_trans (le_of_eq (by ring)) hR)
  rw [← hr] at near
  obtain ⟨R, R0', h⟩ := Longway.all_way (r := r) (r₂ := R₀ + 2 * (β - α) + 4) (L := L) many sV sN a₁ a₂ a₃ b₃ b₂ b₁ w₃.le (by linarith) tame v0' L0 even₀ wide
  refine ⟨R, R0', fun c₁ C' c0 C0' => ⟨c₁ / (L + 1), by positivity, fun δ ε δ0 few ε0 => ?_⟩⟩
  obtain ⟨t₀, t0, h⟩ := h c₁ C' c0 C0' δ ε δ0 few ε0
  refine ⟨t₀, t0, fun W _ _ _ K₁ hm hf E sE self D flat τ τ0 => ?_⟩
  obtain ⟨Kₑ, -, near⟩ := near W E D flat
  obtain ⟨q, p, M, c, A, h⟩ := h W K₁ hm hf E sE self Kₑ (fun K Ψ Ψ₁ Ψ₂ => Solves univ K metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂ ∧ Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂) (fun K Ψ Ψ₁ Ψ₂ h => h.1) (fun K hK Ψ Ψ₁ Ψ₂ h => near K hK Ψ Ψ₁ Ψ₂ h.1 h.2) τ τ0
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, h⟩ := h η η0
  refine ⟨max K₀ Kₑ, K1.trans (le_max_left _ _), fun K hK Ψ Ψ₁ Ψ₂ so st s₀ k₀ => ?_⟩
  obtain ⟨G, hG, sum, rest⟩ := h K ((le_max_left _ _).trans hK) Ψ Ψ₁ Ψ₂ ⟨so, st⟩ s₀ k₀
  refine ⟨G, hG, le_trans ?_ sum, rest⟩
  have part := whole_part (r := r) (r₂ := R₀ + 2 * (β - α) + 4) (a₁.trans a₂).le (b₂.trans b₁).le (by linarith) (continuousOn_univ.mp so.cont) (fun i => continuousOn_univ.mp (so.cont₁ i)) (near K ((le_max_right _ _).trans hK) Ψ Ψ₁ Ψ₂ so st)
  have q0 : 0 ≤ ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => by positivity
  calc c₁ / (L + 1) / (1 + ε) * ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ≤ c₁ / (L + 1) / (1 + ε) * ((L + 1) * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = c₁ / (1 + ε) * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2 := by field_simp

/-- **Time in every state of a universe of relativity with one size, with the least time chosen before the other matter.** This is `Allthrough.every_state_at_rest` with the order of the choices changed. The time `t₀` for which every good history lasts is chosen before the space `W` of the other matter and before its energy `h a`. The time is the one of clocks at rest. -/
theorem every_state_at_rest {V : (Fin (n + 1) → ℝ) → ℝ} (sV : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) V)
    {α α₁ α₂ β₂ β₁ β v C₁ a₀ R₀ R₁ r : ℝ} (v0 : 0 < v) (low : ∀ q : Fin (n + 1) → ℝ, q 0 ∈ Icc α β → v ≤ V q) (rate : ∀ q : Fin (n + 1) → ℝ, q 0 ∈ Icc α β → |hill V q 0| ≤ C₁ * V q) (P Θ : ℝ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (w : α₂ < β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (h₀ : a₀ ∈ Icc α β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1) (hR : √n * (R₀ + 2 * (β - α) + 5) + (β - α) + 1 ≤ R₁)
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R, 0 < R ∧ ∀ c₁ C' : ℝ, 0 < c₁ → 0 ≤ C' → ∃ c₀, 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < v → 0 < ε → ∃ t₀, 0 < t₀ ∧ ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (K₁ : ℝ), Longway.Missed W M₀ R c₁ K₁ → Longway.Fast W M₀ R C' →
      ∀ (h : ℝ → W →L[ℂ] W), ContDiff ℝ (2 * (n + 1) + 1 : ℕ) h → (∀ a u v, ⟪h a u, v⟫_ℂ = ⟪u, h a v⟫_ℂ) →
      ∀ τ, 0 < τ → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 V (content h) Ψ Ψ₁ Ψ₂ → Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ → ∀ s₀ k₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ Lives V h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) ∧ c₀ / (1 + ε) * ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
        ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ¬Lives V h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) := by
  have sub : ∀ q : Fin (n + 1) → ℝ, q 0 ∈ Icc α₁ β₁ → q 0 ∈ Icc α β := fun q hq => ⟨a₁.le.trans hq.1, hq.2.trans b₁.le⟩
  have t := Fieldhistories.relativity_tame (n := n) (fun _ => ∅) one_pos 0 α₁ β₁
  have tame : Fieldhistories.Tame V proper α₁ β₁ v (max C₁ 6) (Real.exp (3 * (β₁ - α₁))) :=
    ⟨fun q hq => low q (sub q hq), fun q hq => (rate q (sub q hq)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (v0.le.trans (low q (sub q hq)))), t.pos, t.pace, fun q hq => (t.lapse q hq).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (t.pos q hq).le)⟩
  have rate' : ∀ q : Fin (n + 1) → ℝ, q 0 ∈ Icc α β → |fderiv ℝ V q (along 0)| ≤ max C₁ 0 * V q := fun q hq => (rate q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (v0.le.trans (low q hq)))
  obtain ⟨R, R0', H⟩ := every_state (m := 2 * (n + 1)) (N := proper) (by omega) sV proper_smooth P Θ a₁ a₂ w b₂ b₁ v0 (le_max_right _ _) rate' tame v0 h₀ R0 hr hR even₀ wide
  refine ⟨R, R0', fun c₁ C' c0 C0' => ?_⟩
  obtain ⟨c₀, c0', H⟩ := H c₁ C' c0 C0'
  refine ⟨c₀, c0', fun δ ε δ0 few ε0 => ?_⟩
  obtain ⟨t₀, t0, H⟩ := H δ ε δ0 few ε0
  refine ⟨t₀, t0, fun W _ _ _ K₁ hm hf h sh self τ τ0 => ?_⟩
  obtain ⟨D, flat⟩ := content_flat (sV.of_le (by norm_cast; omega)) (sh.of_le (by norm_cast; omega)) self v0 low rate
  have self' : ∀ (q : Fin (n + 1) → ℝ) u v, ⟪content h q u, v⟫_ℂ = ⟪u, content h q v⟫_ℂ := fun q u v => by
    rw [content, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, self]
  obtain ⟨q, p, M, c, A, H⟩ := H W K₁ hm hf (content h) (content_smooth sh) self' D flat τ τ0
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, H⟩ := H η η0
  refine ⟨K₀, K1, fun K hK Ψ Ψ₁ Ψ₂ so st s₀ k₀ => ?_⟩
  obtain ⟨G, hG, sum, rest⟩ := H K hK Ψ Ψ₁ Ψ₂ so st s₀ k₀
  exact ⟨G, fun x hx => ⟨good_place (hG x hx), lives (hG x hx)⟩, sum, fun F hF => rest F fun x hx => ⟨(hF x hx).1, fun b => (hF x hx).2 (lives b)⟩⟩

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **Every state of a universe like ours contains time, and the good histories last a time that does not depend on the other matter.** This is `Likeours.time_in_every_state` with the order of the choices changed: the room `R`, the part `c₀` and, for each `δ` and `ε`, the time `t₀ > 0` are chosen before the energy `h` of the other matter. Every good history lasts at least `t₀`, whatever `h` is. Only the least `K` depends on `h`. -/
theorem time_before_content [CompleteSpace W] {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) U) (sQ : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) Q) {Λ D L k : ℝ} (U0 : ∀ f, Λ ≤ U f) (Q0 : ∀ f, 0 ≤ Q f) (D0 : 0 ≤ D) (L0 : 0 ≤ L) (Λ0 : 0 < Λ)
    {α α₁ α₂ β₂ β₁ β a₀ R₀ R₁ r : ℝ} (bend : k < Real.exp (2 * α) * Λ) (P Θ : ℝ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (w : α₂ < β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (h₀ : a₀ ∈ Icc α β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1) (hR : √n * (R₀ + 2 * (β - α) + 5) + (β - α) + 1 ≤ R₁)
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < Real.exp (4 * α) * (Real.exp (2 * α) * Λ - k) → 0 < ε → ∃ t₀, 0 < t₀ ∧
      ∀ (h : ℝ → W →L[ℂ] W), ContDiff ℝ (2 * (n + 1) + 1 : ℕ) h → (∀ a u v, ⟪h a u, v⟫_ℂ = ⟪u, h a v⟫_ℂ) →
      ∀ τ, 0 < τ → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂,
      Solves univ K metric 0 0 0 0 (ours U Q D L k) (content h) Ψ Ψ₁ Ψ₂ → Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ → ∀ s₀ k₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ Lives (ours U Q D L k) h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) ∧ c₀ / (1 + ε) * ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
        ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ¬Lives (ours U Q D L k) h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) := by
  obtain ⟨v0, low, rate⟩ := ours_positive (β := β) (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) U0 Q0 D0 L0 Λ0 bend
  obtain ⟨R, R0', H⟩ := every_state_at_rest (ours_smooth sU sQ D L k) v0 low rate P Θ a₁ a₂ w b₂ b₁ h₀ R0 hr hR even₀ wide
  obtain ⟨c₁, K₁, c0, -, hm⟩ := Longway.missed (W := W) M₀ R0'
  obtain ⟨C', C0', hf⟩ := Longway.fast (W := W) wide even₀ R0'
  obtain ⟨c₀, c0', H⟩ := H c₁ C' c0 C0'
  refine ⟨R, c₀, R0', c0', fun δ ε δ0 few ε0 => ?_⟩
  obtain ⟨t₀, t0, H⟩ := H δ ε δ0 few ε0
  exact ⟨t₀, t0, fun h sh self => H W K₁ hm hf h sh self⟩

/-- **The state with a given start.** The universe is the one of `time_before_content`, with the energy `h` of the other matter. The numbers `P` and `Θ` are right for all states with the start `S`, `φ`, `φ₁` at the size `a₀` (`good`), and `Goal K Ψ` holds for every state that obeys the equation and meets the condition with `P` and `Θ`, for `K ≥ K₀`. Then for every large `K` there is exactly one state with this start, it is not zero between the sizes `α₂` and `β₂` and below the field `r`, and `Goal K Ψ` holds for it. -/
theorem joined [CompleteSpace W] {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) U) (sQ : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) Q) {Λ D L k : ℝ} (U0 : ∀ f, Λ ≤ U f) (Q0 : ∀ f, 0 ≤ Q f) (D0 : 0 ≤ D) (L0 : 0 ≤ L) (Λ0 : 0 < Λ)
    {h : ℝ → W →L[ℂ] W} (sh : ContDiff ℝ (2 * (n + 1) + 1 : ℕ) h) (self : ∀ a u v, ⟪h a u, v⟫_ℂ = ⟪u, h a v⟫_ℂ)
    {α α₁ α₂ β₂ β₁ β a₀ R₀ r : ℝ} (bend : k < Real.exp (2 * α) * Λ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (w : α₂ < β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (h₀ : a₀ ∈ Icc α β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1)
    {S : (Fin n → ℝ) → ℝ} {φ φ₁ : (Fin n → ℝ) → W} (sS : ContDiff ℝ (2 * n + 2 : ℕ) S) (sφ : ContDiff ℝ (2 * n + 2 : ℕ) φ) (sφ₁ : ContDiff ℝ (2 * n + 2 : ℕ) φ₁) (some : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (φ f ≠ 0 ∨ φ₁ f ≠ 0)) {P Θ : ℝ}
    (good : ∀ K : ℝ, 1 ≤ K → ∀ (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (Ψ₂ : Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W), Two Ψ Ψ₁ Ψ₂ → (∀ f, Ψ (join a₀ f) = fast K S φ f) → (∀ f, Ψ₁ 0 (join a₀ f) = (Complex.I * K) • fast K S φ₁ f) → Fieldwide.Bounded K a₀ R₀ (√n * (R₀ + 2 * (β - α) + 5) + (β - α) + 1) P Θ Ψ Ψ₁ Ψ₂)
    {Goal : ℝ → ((Fin (n + 1) → ℝ) → W) → Prop} {K₀ : ℝ} (K1 : 1 ≤ K₀)
    (H : ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 (ours U Q D L k) (content h) Ψ Ψ₁ Ψ₂ → Fieldwide.Bounded K a₀ R₀ (√n * (R₀ + 2 * (β - α) + 5) + (β - α) + 1) P Θ Ψ Ψ₁ Ψ₂ → Goal K Ψ) :
    ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∃ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 (ours U Q D L k) (content h) Ψ Ψ₁ Ψ₂ ∧
      (∀ f, Ψ (join a₀ f) = Complex.exp (Complex.I * (K * S f : ℝ)) • φ f ∧ Ψ₁ 0 (join a₀ f) = (Complex.I * K) • Complex.exp (Complex.I * (K * S f : ℝ)) • φ₁ f) ∧
      (∀ Ψ' Ψ₁' Ψ₂', Solves univ K metric 0 0 0 0 (ours U Q D L k) (content h) Ψ' Ψ₁' Ψ₂' → (∀ f, Ψ' (join a₀ f) = Ψ (join a₀ f) ∧ Ψ₁' 0 (join a₀ f) = Ψ₁ 0 (join a₀ f)) → Ψ' = Ψ) ∧
      0 < ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ∧ Goal K Ψ := by
  obtain ⟨v0, low, rate⟩ := ours_positive (β := β) (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) U0 Q0 D0 L0 Λ0 bend
  obtain ⟨C, flat⟩ := content_flat ((ours_smooth sU sQ D L k).of_le (by norm_cast; omega)) (sh.of_le (by norm_cast; omega)) self v0 low rate
  obtain ⟨K₁, -, there⟩ := Anystart.state_there (r := r) P Θ flat h₀ (by linarith) (a₁.trans a₂).le w (b₂.trans b₁).le R0 hr le_rfl
  refine ⟨max K₀ K₁, K1.trans (le_max_left _ _), fun K hK' => ?_⟩
  have hK := (le_max_left _ _).trans hK'
  have K0 : K ≠ 0 := by linarith
  have sV : ContDiff ℝ (2 * n + 2 : ℕ) (ours U Q D L k) := ours_smooth (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) D L k
  have sE : ContDiff ℝ (2 * n + 2 : ℕ) (content (n := n) h) := content_smooth (sh.of_le (by norm_cast; omega))
  obtain ⟨Ψ, Ψ₁, Ψ₂, so, st⟩ := every_start K0 sV sE a₀ (fast_smooth K sS sφ) ((fast_smooth K sS sφ₁).const_smul (Complex.I * (K : ℂ)))
  have b := good K (K1.trans hK) Ψ Ψ₁ Ψ₂ ((same_equation K0).mp so).1 (fun f => (st f).1) fun f => (st f).2
  have ne : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (Ψ (join a₀ f) ≠ 0 ∨ Ψ₁ 0 (join a₀ f) ≠ 0) := by
    obtain ⟨f, hf, h⟩ := some
    have K' : Complex.I * (K : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast K0)
    refine ⟨f, hf, h.imp (fun h => ?_) fun h => ?_⟩
    · rw [(st f).1]; exact smul_ne_zero (Complex.exp_ne_zero _) h
    · rw [(st f).2]; exact smul_ne_zero K' (smul_ne_zero (Complex.exp_ne_zero _) h)
  exact ⟨Ψ, Ψ₁, Ψ₂, so, st, fun Ψ' Ψ₁' Ψ₂' so' st' => (only_one K0 sV.continuous sE.continuous so' so st').1, there K ((le_max_right _ _).trans hK') Ψ Ψ₁ Ψ₂ so b ne, H K hK Ψ Ψ₁ Ψ₂ so b⟩

/-- **Every smooth start belongs to exactly one state, this state tells time, and the good histories last a time that does not depend on the other matter.** This is `Anystart.every_start_tells_time` with the order of the choices changed. The start `S`, `φ`, `φ₁` at the size `a₀` is given. The room `R`, the part `c₀` and, for each `δ` and `ε`, the time `t₀ > 0` are chosen before the energy `h` of the other matter: for every `h` and every large `K` the one state with this start is not zero in the region, and nearly all of what it says there comes from starts that tell the time of clocks at rest until the universe leaves the range of sizes, which takes at least the time `t₀`. -/
theorem start_before_content [CompleteSpace W] {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) U) (sQ : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) Q) {Λ D L k : ℝ} (U0 : ∀ f, Λ ≤ U f) (Q0 : ∀ f, 0 ≤ Q f) (D0 : 0 ≤ D) (L0 : 0 ≤ L) (Λ0 : 0 < Λ)
    {α α₁ α₂ β₂ β₁ β a₀ R₀ r : ℝ} (bend : k < Real.exp (2 * α) * Λ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (w : α₂ < β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (h₀ : a₀ ∈ Icc α β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1)
    {S : (Fin n → ℝ) → ℝ} {φ φ₁ : (Fin n → ℝ) → W} (sS : ContDiff ℝ (2 * n + 2 : ℕ) S) (sφ : ContDiff ℝ (2 * n + 2 : ℕ) φ) (sφ₁ : ContDiff ℝ (2 * n + 2 : ℕ) φ₁) (some : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (φ f ≠ 0 ∨ φ₁ f ≠ 0))
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < Real.exp (4 * α) * (Real.exp (2 * α) * Λ - k) → 0 < ε → ∃ t₀, 0 < t₀ ∧
      ∀ (h : ℝ → W →L[ℂ] W), ContDiff ℝ (2 * (n + 1) + 1 : ℕ) h → (∀ a u v, ⟪h a u, v⟫_ℂ = ⟪u, h a v⟫_ℂ) →
      ∀ τ, 0 < τ → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K →
      ∃ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 (ours U Q D L k) (content h) Ψ Ψ₁ Ψ₂ ∧
        (∀ f, Ψ (join a₀ f) = Complex.exp (Complex.I * (K * S f : ℝ)) • φ f ∧ Ψ₁ 0 (join a₀ f) = (Complex.I * K) • Complex.exp (Complex.I * (K * S f : ℝ)) • φ₁ f) ∧
        (∀ Ψ' Ψ₁' Ψ₂', Solves univ K metric 0 0 0 0 (ours U Q D L k) (content h) Ψ' Ψ₁' Ψ₂' → (∀ f, Ψ' (join a₀ f) = Ψ (join a₀ f) ∧ Ψ₁' 0 (join a₀ f) = Ψ₁ 0 (join a₀ f)) → Ψ' = Ψ) ∧
        0 < ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ∧
        ∀ s₀ k₀ : Fin (n + 1) → ℝ, ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ Lives (ours U Q D L k) h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) ∧ c₀ / (1 + ε) * ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
          ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ¬Lives (ours U Q D L k) h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) := by
  have two : ((2 : ℕ) : WithTop ℕ∞) ≤ ((2 * n + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_add_left 2 (2 * n)
  have one : ((1 : ℕ) : WithTop ℕ∞) ≤ ((2 * n + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 2)
  obtain ⟨P, Θ, good⟩ := Anystart.bounded_start (R₀ := R₀) (sS.of_le two) (sφ.of_le two) (sφ₁.of_le one) some (√n * (R₀ + 2 * (β - α) + 5) + (β - α) + 1)
  obtain ⟨R, c₀, R0', c0, H⟩ := time_before_content (W := W) sU sQ U0 Q0 D0 L0 Λ0 bend P Θ a₁ a₂ w b₂ b₁ h₀ R0 hr le_rfl even₀ wide
  refine ⟨R, c₀, R0', c0, fun δ ε δ0 few ε0 => ?_⟩
  obtain ⟨t₀, t0, H⟩ := H δ ε δ0 few ε0
  refine ⟨t₀, t0, fun h sh self τ τ0 => ?_⟩
  obtain ⟨q, p, M, c, A, H⟩ := H h sh self τ τ0
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, H⟩ := H η η0
  exact joined sU sQ U0 Q0 D0 L0 Λ0 sh self bend a₁ a₂ w b₂ b₁ h₀ R0 hr sS sφ sφ₁ some (fun K hK Ψ Ψ₁ Ψ₂ t d₀ d₁ => good hK t d₀ d₁) K1 H

#print axioms every_state
#print axioms every_state_at_rest
#print axioms time_before_content
#print axioms joined
#print axioms start_before_content

end Longenough
