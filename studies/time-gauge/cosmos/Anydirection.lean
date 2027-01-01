import Anywindow
import Backwards

/- **Nearly all of each state tells time in both directions, with the same windows.**

`Smallwindow` follows nearly all starts of a state forward in time, until the size of space leaves a range. Here the same starts are followed backward too. Nothing new is asked of the universe or of the state. The theorems on packets hold for any smooth lapse, also for a negative one.

**What is proved.** `all_way_any`, `every_state_any` and `at_rest_any` are the theorems of `Smallwindow` for the lapse `κ N`, with `κ = 1` or `κ = -1`. The radius `R` of the windows is given before the direction. Every `R > 0` is allowed for which the windows along the histories stay where the state is bounded, and there is such an `R` (`some_window`). So one `R`, one grid of starts and one weight of each start serve both directions.

**What this does not show.** All limits of `Allthrough` stay. The two directions are not joined here; this is done in `Clockbothways`. The packets that go backward from a start are another family than those that go forward. Both have the same shape at the start. -/
namespace Anydirection
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Manystarts Manytones Familypackets Mostof Mostgood Mostgravity Everyfield Wholeway Fieldhistories
open Fieldway hiding follow
open Allthrough hiding all_way every_state
open Anywindow Backwards

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **There is a window for both directions.** -/
theorem some_window {α α₁ β₁ β r' r₂ : ℝ} (a₁ : α < α₁) (b₁ : β₁ < β) (rr : r' < r₂) : ∃ R, 0 < R ∧ Metric.cthickening R (box α₁ β₁ r' : Set (Fin (n + 1) → ℝ)) ⊆ room α β r₂ :=
  (box_compact α₁ β₁ r').exists_cthickening_subset_open (room_open α β r₂) fun _ hq => ⟨⟨a₁.trans_le hq.1.1, hq.1.2.trans_lt b₁⟩, fun x => (hq.2 x).trans_lt rr⟩

/-- **Nearly all of each state tells time all the way, in both directions and with the same windows.** As `Smallwindow.all_way`, for the lapse `κ N` with `κ = 1` or `κ = -1`. Every radius `R` of the windows is allowed that is small enough for the range. -/
theorem all_way_any [CompleteSpace W] {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (many : 3 * (n + 1) ≤ 2 * m) (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) (self : ∀ q u v, ⟪E q u, v⟫_ℂ = ⟪u, E q v⟫_ℂ)
    {α α₁ α₂ α₃ β₃ β₂ β₁ β r r₂ L Kₑ v C₁ C₂ : ℝ} (a₂ : α₁ < α₂) (a₃ : α₂ < α₃) (b₃ : β₃ < β₂) (b₂ : β₂ < β₁) (w : α₃ ≤ β₃) (tame : Tame V N α₁ β₁ v C₁ C₂) (v0 : 0 < v) (L0 : 0 ≤ L) {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j)
    {κ : ℝ} (sign : κ = 1 ∨ κ = -1) {R : ℝ} (R0 : 0 < R) (hR : Metric.cthickening R (box α₁ β₁ (r + 1 + (β₁ - α₁) + 1) : Set (Fin (n + 1) → ℝ)) ⊆ room α β r₂)
    (State : ℝ → ((Fin (n + 1) → ℝ) → W) → (Fin (n + 1) → (Fin (n + 1) → ℝ) → W) → (Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W) → Prop)
    (solves : ∀ K Ψ Ψ₁ Ψ₂, State K Ψ Ψ₁ Ψ₂ → Solves univ K metric (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) V E Ψ Ψ₁ Ψ₂)
    (near : ∀ K, Kₑ ≤ K → ∀ Ψ Ψ₁ Ψ₂, State K Ψ Ψ₁ Ψ₂ → ∫ q in box α β r₂, (‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) ≤ L * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2) :
    ∃ c₀, 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → C₂ * δ < v → 0 < ε → ∃ t₀, 0 < t₀ ∧ ∀ τ, 0 < τ → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, State K Ψ Ψ₁ Ψ₂ → ∀ a₀ b₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, Through κ V E N α β α₁ β₁ t₀ (box α₂ β₂ (r + 1)) M₀ δ τ R η q p M c A K Ψ (start K R a₀ b₀ x)) ∧ c₀ / (1 + ε) * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) ∧
        ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K a₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ¬Through κ V E N α β α₁ β₁ t₀ (box α₂ β₂ (r + 1)) M₀ δ τ R η q p M c A K Ψ (start K R a₀ b₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) := by
  have αβ : α₁ ≤ β₁ := by linarith
  obtain ⟨c₀, c0, h⟩ := follow_any (N := way κ N) (r' := r + 1 + (β₁ - α₁) + 1) many sV sE (way_smooth κ sN) self a₂.le a₃ b₃ b₂.le (by linarith) L0 even₀ wide R0 hR State solves near
  refine ⟨c₀, c0, fun δ ε δ0 few ε0 => ?_⟩
  obtain ⟨C0, l0⟩ := least_pos αβ tame few
  obtain ⟨ρ, ρ0, h⟩ := h δ ε δ0 ε0
  obtain ⟨b, hb⟩ : ∃ b, b = most α₁ β₁ v C₁ C₂ ρ δ + 1 := ⟨_, rfl⟩
  have b0 : 0 < b := by
    have : 0 ≤ most α₁ β₁ v C₁ C₂ ρ δ := mul_nonneg ρ0.le (Real.exp_pos _).le
    linarith
  have n0 : 0 < N fun _ => α₁ := tame.pos _ ⟨le_rfl, αβ⟩
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = min (α₂ - α₁) (β₁ - β₂) / (C₂ * N (fun _ => α₁) * b) := ⟨_, rfl⟩
  refine ⟨t₀, by rw [ht₀]; exact div_pos (lt_min (by linarith) (by linarith)) (by positivity), fun τ τ0 => ?_⟩
  obtain ⟨J, hJ⟩ := exists_nat_gt ((β₁ - α₁) / least N α₁ v C₂ δ / τ)
  rw [div_lt_iff₀ τ0] at hJ
  obtain ⟨q, p, M, c, A, h⟩ := h J (fun j => j * τ) (max ρ b) (by simp) (fun j => by positivity) (le_max_left _ _)
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, h⟩ := h η η0
  refine ⟨K₀, K1, fun K hK Ψ Ψ₁ Ψ₂ st a₀ b₀ => ?_⟩
  obtain ⟨G, hG, sum, rest⟩ := h K hK Ψ Ψ₁ Ψ₂ st a₀ b₀
  have is : ∀ z, Follows V E (way κ N) α β (box α₂ β₂ (r + 1)) (box α₁ β₁ (r + 1 + (β₁ - α₁) + 1)) M₀ ρ δ (max ρ b) R η J (fun j => j * τ) q p M c A K Ψ z → Through κ V E N α β α₁ β₁ t₀ (box α₂ β₂ (r + 1)) M₀ δ τ R η q p M c A K Ψ z := fun z ⟨near, j, hj, tells, lasts, top⟩ => by
    obtain ⟨t, t0, t1, q', p', y, q0, p0, stays, leaves⟩ := reaches sV sE sN tame v0 few ρ0.le (z := (z.1, κ • z.2)) (turn_starts sign ⟨⟨⟨a₂.le.trans tells.place.1.1, tells.place.1.2.trans b₂.le⟩, tells.place.2⟩, near, tells.rule⟩)
    obtain ⟨q₂, p₂, y₂, q₂0, p₂0, stays₂⟩ := lasts
    have le : j * τ ≤ t := last sV sE sN tame.pos t0 y leaves (motion_back sign y₂) (by rw [q₂0, q0]) (by rw [p₂0, p0]) fun s hs => (stays₂ s hs).1.1
    have jJ : j < J := by
      refine lt_of_le_of_ne hj fun e => ?_
      rw [e] at le
      linarith
    have lt : t < (j + 1) * τ := by
      by_contra no
      push_neg at no
      refine top jJ ⟨q', fun s => κ • p' s, motion_turn sign ⟨fun s hs => y.goes s ⟨hs.1, hs.2.trans ?_⟩, fun s hs => y.pushed s ⟨hs.1, hs.2.trans ?_⟩⟩, q0, by show κ • p' 0 = z.2; rw [p0]; exact twice_turn sign _, fun s hs => ?_⟩
      · push_cast; exact no
      · push_cast; exact no
      · obtain ⟨a, a'⟩ := stays s ⟨hs.1, hs.2.trans (by push_cast; exact no)⟩
        rw [norm_turn sign]
        exact ⟨a, a'.trans (by rw [← hb]; exact le_max_right _ _)⟩
    have o : (timed V E N).Smooth m := total_smooth fun _ => times_smooth (law_smooth sV sE) sN
    refine ⟨t, q', p', y, q0, p0, fun s hs => (stays s hs).1.1, leaves, ht₀.le.trans (long sV sE sN tame C0 b0 t0 y (fun s hs => ⟨(stays s hs).1.1, (stays s hs).2.trans hb.ge⟩) q0 leaves tells.place.1), j, le, lt, tells, fun s hs => ?_⟩
    exact (motion_one o (motion_back sign tells.history) ⟨fun s hs => y.goes s ⟨hs.1, hs.2.trans le⟩, fun s hs => y.pushed s ⟨hs.1, hs.2.trans le⟩⟩ (by rw [tells.start.1, q0]) (by show κ • p j z 0 = p' 0; rw [tells.start.2, p0]) s hs).1
  exact ⟨G, fun x hx => is _ (hG x hx), sum, fun F hF => rest F fun x hx => ⟨(hF x hx).1, fun b => (hF x hx).2 (is _ b)⟩⟩

/-- **Every state tells time in both directions**, with the same windows. As `Smallwindow.every_state`, for the lapse `κ N` with `κ = 1` or `κ = -1`. -/
theorem every_state_any [CompleteSpace W] {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (many : 3 * (n + 1) ≤ 2 * m) (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) (self : ∀ q u v, ⟪E q u, v⟫_ℂ = ⟪u, E q v⟫_ℂ)
    {α α₁ α₂ β₂ β₁ β v C v' C₁ C₂ a₀ R₀ R₁ r : ℝ} (P Θ : ℝ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (w : α₂ < β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (flat : Fieldflow.Tame α β v C V E) (tame : Fieldhistories.Tame V N α₁ β₁ v' C₁ C₂) (v0 : 0 < v') (h₀ : a₀ ∈ Icc α β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1) (hR : √n * (R₀ + 2 * (β - α) + 5) + (β - α) + 1 ≤ R₁)
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j)
    {κ : ℝ} (sign : κ = 1 ∨ κ = -1) {R : ℝ} (R0' : 0 < R) (hR' : Metric.cthickening R (box α₁ β₁ (r + 1 + (β₁ - α₁) + 1) : Set (Fin (n + 1) → ℝ)) ⊆ room α β (R₀ + 2 * (β - α) + 4)) :
    ∃ c₀, 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → C₂ * δ < v' → 0 < ε → ∃ t₀, 0 < t₀ ∧ ∀ τ, 0 < τ → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ → ∀ s₀ k₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, Through κ V E N α β α₁ β₁ t₀ (box α₂ β₂ (r + 1)) M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) ∧ c₀ / (1 + ε) * ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
        ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ¬Through κ V E N α β α₁ β₁ t₀ (box α₂ β₂ (r + 1)) M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) := by
  have D0 : 0 < β - α := by linarith
  obtain ⟨α₃, hα₃⟩ : ∃ α₃, α₃ = (2 * α₂ + β₂) / 3 := ⟨_, rfl⟩
  obtain ⟨β₃, hβ₃⟩ : ∃ β₃, β₃ = (α₂ + 2 * β₂) / 3 := ⟨_, rfl⟩
  have a₃ : α₂ < α₃ := by linarith
  have b₃ : β₃ < β₂ := by linarith
  have w₃ : α₃ < β₃ := by linarith
  obtain ⟨L, Kₑ, L0, -, near⟩ := Fieldwide.wide (P := P) (Θ := Θ) (r₂ := R₀ + 2 * (β - α) + 4) (R₁ := R₁) flat h₀ ((a₁.trans a₂).trans a₃).le w₃ ((b₃.trans b₂).trans b₁).le R0 (by linarith) (le_trans (le_of_eq (by ring)) hR)
  rw [← hr] at near
  obtain ⟨c₀, c0, h⟩ := all_way_any (r := r) (r₂ := R₀ + 2 * (β - α) + 4) (Kₑ := Kₑ) many sV sE sN self a₂ a₃ b₃ b₂ w₃.le tame v0 L0 even₀ wide sign R0' hR' (fun K Ψ Ψ₁ Ψ₂ => Solves univ K metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂ ∧ Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂) (fun K Ψ Ψ₁ Ψ₂ h => h.1)
    fun K hK Ψ Ψ₁ Ψ₂ h => near K hK Ψ Ψ₁ Ψ₂ h.1 h.2
  refine ⟨c₀ / (L + 1), by positivity, fun δ ε δ0 few ε0 => ?_⟩
  obtain ⟨t₀, t0, h⟩ := h δ ε δ0 few ε0
  refine ⟨t₀, t0, fun τ τ0 => ?_⟩
  obtain ⟨q, p, M, c, A, h⟩ := h τ τ0
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, h⟩ := h η η0
  refine ⟨max K₀ Kₑ, K1.trans (le_max_left _ _), fun K hK Ψ Ψ₁ Ψ₂ so st s₀ k₀ => ?_⟩
  obtain ⟨G, hG, sum, rest⟩ := h K ((le_max_left _ _).trans hK) Ψ Ψ₁ Ψ₂ ⟨so, st⟩ s₀ k₀
  refine ⟨G, hG, le_trans ?_ sum, rest⟩
  have part := whole_part (r := r) (r₂ := R₀ + 2 * (β - α) + 4) (a₁.trans a₂).le (b₂.trans b₁).le (by linarith) (continuousOn_univ.mp so.cont) (fun i => continuousOn_univ.mp (so.cont₁ i)) (near K ((le_max_right _ _).trans hK) Ψ Ψ₁ Ψ₂ so st)
  have q0 : 0 ≤ ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => by positivity
  calc c₀ / (L + 1) / (1 + ε) * ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ≤ c₀ / (L + 1) / (1 + ε) * ((L + 1) * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = c₀ / (1 + ε) * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2 := by field_simp

/-- **Time in every state of a universe of relativity with one size, in both directions**, with the same windows. As `Smallwindow.at_rest`. For `κ = 1` the histories go on from the start, and for `κ = -1` they go back from it (`Alive`). -/
theorem at_rest_any [CompleteSpace W] {V : (Fin (n + 1) → ℝ) → ℝ} (sV : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) V) {h : ℝ → W →L[ℂ] W} (sh : ContDiff ℝ (2 * (n + 1) + 1 : ℕ) h) (self : ∀ a u v, ⟪h a u, v⟫_ℂ = ⟪u, h a v⟫_ℂ)
    {α α₁ α₂ β₂ β₁ β v C₁ a₀ R₀ R₁ r : ℝ} (v0 : 0 < v) (low : ∀ q, q 0 ∈ Icc α β → v ≤ V q) (rate : ∀ q, q 0 ∈ Icc α β → |hill V q 0| ≤ C₁ * V q) (P Θ : ℝ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (w : α₂ < β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (h₀ : a₀ ∈ Icc α β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1) (hR : √n * (R₀ + 2 * (β - α) + 5) + (β - α) + 1 ≤ R₁)
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j)
    {κ : ℝ} (sign : κ = 1 ∨ κ = -1) {R : ℝ} (R0' : 0 < R) (hR' : Metric.cthickening R (box α₁ β₁ (r + 1 + (β₁ - α₁) + 1) : Set (Fin (n + 1) → ℝ)) ⊆ room α β (R₀ + 2 * (β - α) + 4)) :
    ∃ c₀, 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < v → 0 < ε → ∃ t₀, 0 < t₀ ∧ ∀ τ, 0 < τ → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂,
      Solves univ K metric 0 0 0 0 V (content h) Ψ Ψ₁ Ψ₂ → Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ → ∀ s₀ k₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ Alive κ V h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) ∧ c₀ / (1 + ε) * ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
        ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ¬Alive κ V h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) := by
  obtain ⟨C, flat⟩ := content_flat (sV.of_le (by norm_cast; omega)) (sh.of_le (by norm_cast; omega)) self v0 low rate
  have self' : ∀ (q : Fin (n + 1) → ℝ) u v, ⟪content h q u, v⟫_ℂ = ⟪u, content h q v⟫_ℂ := fun q u v => by
    rw [content, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, self]
  have sub : ∀ q : Fin (n + 1) → ℝ, q 0 ∈ Icc α₁ β₁ → q 0 ∈ Icc α β := fun q hq => ⟨a₁.le.trans hq.1, hq.2.trans b₁.le⟩
  have t := Fieldhistories.relativity_tame (n := n) (fun _ => ∅) one_pos 0 α₁ β₁
  have tame : Fieldhistories.Tame V proper α₁ β₁ v (max C₁ 6) (Real.exp (3 * (β₁ - α₁))) :=
    ⟨fun q hq => low q (sub q hq), fun q hq => (rate q (sub q hq)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (v0.le.trans (low q (sub q hq)))), t.pos, t.pace, fun q hq => (t.lapse q hq).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (t.pos q hq).le)⟩
  obtain ⟨c₀, c0, H⟩ := every_state_any (m := 2 * (n + 1)) (N := proper) (by omega) sV (content_smooth sh) proper_smooth self' P Θ a₁ a₂ w b₂ b₁ flat tame v0 h₀ R0 hr hR even₀ wide sign R0' hR'
  refine ⟨c₀, c0, fun δ ε δ0 few ε0 => ?_⟩
  obtain ⟨t₀, t0, H⟩ := H δ ε δ0 few ε0
  refine ⟨t₀, t0, fun τ τ0 => ?_⟩
  obtain ⟨q, p, M, c, A, H⟩ := H τ τ0
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, H⟩ := H η η0
  refine ⟨K₀, K1, fun K hK Ψ Ψ₁ Ψ₂ so st s₀ k₀ => ?_⟩
  obtain ⟨G, hG, sum, rest⟩ := H K hK Ψ Ψ₁ Ψ₂ so st s₀ k₀
  exact ⟨G, fun x hx => ⟨through_place (hG x hx), alive (hG x hx)⟩, sum, fun F hF => rest F fun x hx => ⟨(hF x hx).1, fun b => (hF x hx).2 (alive b)⟩⟩

#print axioms some_window
#print axioms all_way_any
#print axioms every_state_any
#print axioms at_rest_any
end Anydirection
