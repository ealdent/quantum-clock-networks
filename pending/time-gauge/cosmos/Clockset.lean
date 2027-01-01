import Smallwindow
import Nearstarts
import Clockinside

/- **A clock that is set at one size of space tells how long ago the universe had this size.**

`Clockinside` proves one law in the reading of a clock, for every clock. But the law says nothing if the clock shows all marks equally at all sizes of space. Here the start of the state ties the clock to the size. The other matter is a clock and a rest that do not act on each other. At one size of space `a₀` the clock shows the mark zero, for all fields, in the state and in its slope.

**What is proved.**
1. `since`, `not_other`, `shows_now`: if clock and rest obey Schrödinger's equation along a history and the clock is set at its start, then at the moment `s` the clock shows the mark `s`. The rest is then the rest of the start, moved by its own energy for the time `s`. The clock shows another mark `b` only as strongly as it cannot tell `b` from `s` (`Clockbeside.shown`). `tells_apart`: for marks that differ from `s` by at least `σ` and at most `T'` this is as small as one wants, for a clock with enough levels.
2. `good_near`: a question `Z` that sees nothing at the size `a₀` sees hardly anything in nearly all good histories that start near this size.
3. `clock_tells`: both together, in the one state that belongs to a smooth start of a universe like ours with one size. Nearly all of what the state says at starts with sizes within `d` of `a₀` comes from histories along which the clock shows the time since the universe had the size `a₀`.

**What this does not show.**
* That the clock is set at the size `a₀` is put in by hand. It is a condition on the start and is not derived. The start is chosen at one size, for the state and its slope.
* Only starts with sizes within `d` of `a₀` are counted. Nothing is said about the other starts. A history that only passes near `a₀` later is not treated. The histories go on for the time `s` away from `a₀`, until less than one step `τ` before they leave the range of sizes.
* First `d` is chosen, small enough for `ε` and `ζ`, and then `K`, large enough for `d`. The shortest time `t₀` of the histories is chosen after `d`, and no lower bound for it that holds for all `d` is given. The start is said to be at the size `a₀` only up to `d`, and the time in which a history crosses this slab is not computed.
* The clock is ideal: its levels are evenly spaced and equally strong, nothing disturbs it, and it repeats itself after the time `2 π / ω`. Its levels and its rate are fixed before `K`. No upper bound for the time of a history is given, so `tells_apart` may not reach all moments of a long history.
* The time is the one of clocks at rest. Histories in which space grows and those in which it shrinks are both counted, and nothing chooses between them. -/
namespace Clockset
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Anypart Manystarts Manytones Mostof Mostgood Everyfield Fieldlocal Fieldhistories Allthrough Likeours Fieldexists Anystart Clockbeside Clockinside Nearsize Nearstarts
open Fieldenergy (join)

/-! ### What a clock that was set shows along one history -/

section clock
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {m : ℕ} {ω : ℝ}

/-- The rest, if a clock that is set shows `c`: it is the same rest, times the overlap of the clock with itself. -/
theorem hand_set (m : ℕ) (ω c : ℝ) (y : Y) : hand Y m ω c (set m y) = shown m ω c • y := by
  have s : ((1 / √m : ℝ) : ℂ) * ((1 / √m : ℝ) : ℂ) = 1 / m := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg m)]
    push_cast
    ring
  rw [hand_at]
  simp only [set_at]
  simp_rw [smul_comm _ ((1 / √m : ℝ) : ℂ) y]
  rw [← Finset.smul_sum, ← Finset.sum_smul, smul_smul, smul_smul, s, shown]
  congr 1
  ring

/-- **The part that is not set**: what is left of a state of clock and rest, if the part in which the clock shows the mark zero is taken away. -/
noncomputable def unset (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (m : ℕ) (ω : ℝ) : Both m Y →L[ℂ] Both m Y := ContinuousLinearMap.id ℂ _ - set m ∘L hand Y m ω 0

theorem unset_at (w : Both m Y) : unset Y m ω w = w - set m (hand Y m ω 0 w) := rfl

/-- If the clock is set, nothing is left. -/
theorem unset_set (m0 : m ≠ 0) (y : Y) : unset Y m ω (set m y) = 0 := by
  rw [unset_at, hand_set, shown_zero (Nat.pos_of_ne_zero m0), one_smul, sub_self]

/-- The part that is not set is at most twice as large as the state. -/
theorem unset_le (m0 : m ≠ 0) (ω0 : ω ≠ 0) : ‖unset Y m ω‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun w => ?_
  have h := (hand Y m ω 0).le_of_opNorm_le (hand_le m0 ω0 0) w
  rw [unset_at]
  refine (norm_sub_le _ _).trans ?_
  rw [set_norm (Nat.pos_of_ne_zero m0)]
  linarith

/-- **The clock is set up to `ζ`**: the state is the clock at the mark zero beside some rest, up to the part `ζ` of its size. -/
def Fresh (m : ℕ) (ω ζ : ℝ) (w : Both m Y) : Prop := ‖w - set m (hand Y m ω 0 w)‖ ≤ ζ * ‖w‖

variable [CompleteSpace Y] {g : Y →L[ℂ] Y}

/-- **A clock that was set at the start shows the time since the start.** Let clock and rest obey Schrödinger's equation along a history, up to `η`. At the start they are the clock at the mark zero and the rest `y₀`, up to `ζ`. Then at the moment `s` the rest under the condition that the clock shows `b` is the rest `y₀`, moved by its own energy for the time `s`, times the number `shown m ω (b - s)`. This number is 1 for `b = s`, and `Clockbeside.shown_small` says how small it is for other marks. -/
theorem since (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {T η ζ : ℝ} {x : ℝ → Both m Y} (t : Schrodinger (fun _ => joint m g ω) T η x) {y₀ : Y} (fresh : ‖x 0 - set m y₀‖ ≤ ζ * ‖x 0‖) {s : ℝ} (hs : s ∈ Icc 0 T) (b : ℝ) :
    ‖hand Y m ω b (x s) - shown m ω (b - s) • (own g self).go s y₀‖ ≤ (η + ζ) * ‖x 0‖ := by
  have h := shows self ((hand_moves m0 ω0 g).later (b - s)) t hs
  simp only [sub_add_cancel, add_zero] at h
  have e : hand Y m ω b (x s) - shown m ω (b - s) • (own g self).go s y₀ = (hand Y m ω b (x s) - (own g self).go s (hand Y m ω (b - s) (x 0))) + (own g self).go s (hand Y m ω (b - s) (x 0 - set m y₀)) := by
    rw [map_sub, map_sub, hand_set, map_smul]; abel
  have k : ‖(own g self).go s (hand Y m ω (b - s) (x 0 - set m y₀))‖ ≤ ζ * ‖x 0‖ := by
    rw [LinearIsometry.norm_map]
    exact ((hand Y m ω (b - s)).le_of_opNorm_le (hand_le m0 ω0 _) _).trans ((one_mul _).trans_le fresh)
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add h k)

/-- **At the moment `s` the clock does not show a mark `b` that it can tell from `s`.** What it shows there is at most the overlap `shown m ω (b - s)` and the errors. -/
theorem not_other (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {T η ζ : ℝ} {x : ℝ → Both m Y} (t : Schrodinger (fun _ => joint m g ω) T η x) (fresh : Fresh m ω ζ (x 0)) {s : ℝ} (hs : s ∈ Icc 0 T) (b : ℝ) :
    ‖hand Y m ω b (x s)‖ ≤ (‖shown m ω (b - s)‖ + η + ζ) * ‖x 0‖ := by
  have h := since m0 ω0 self t fresh hs b
  have k : ‖shown m ω (b - s) • (own g self).go s (hand Y m ω 0 (x 0))‖ ≤ ‖shown m ω (b - s)‖ * ‖x 0‖ := by
    rw [norm_smul, LinearIsometry.norm_map]
    exact mul_le_mul_of_nonneg_left (((hand Y m ω 0).le_of_opNorm_le (hand_le m0 ω0 _) _).trans_eq (one_mul _)) (norm_nonneg _)
  have := norm_le_norm_add_norm_sub' (hand Y m ω b (x s)) (shown m ω (b - s) • (own g self).go s (hand Y m ω 0 (x 0)))
  linarith

/-- **At the moment `s` the clock shows the mark `s`**, up to the errors: the rest under this condition is as large as the whole state was at the start. -/
theorem shows_now (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {T η ζ : ℝ} {x : ℝ → Both m Y} (t : Schrodinger (fun _ => joint m g ω) T η x) (fresh : Fresh m ω ζ (x 0)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (1 - η - 2 * ζ) * ‖x 0‖ ≤ ‖hand Y m ω s (x s)‖ := by
  have h := since m0 ω0 self t fresh hs s
  rw [sub_self, shown_zero (Nat.pos_of_ne_zero m0), one_smul] at h
  have a := norm_le_norm_add_norm_sub' (x 0) (set m (hand Y m ω 0 (x 0)))
  rw [set_norm (Nat.pos_of_ne_zero m0)] at a
  have b := norm_le_norm_add_norm_sub ((hand Y m ω s) (x s)) ((own g self).go s (hand Y m ω 0 (x 0)))
  rw [LinearIsometry.norm_map] at b
  have f : ‖x 0 - set m (hand Y m ω 0 (x 0))‖ ≤ ζ * ‖x 0‖ := fresh
  linarith

/-- **A clock with enough levels does not show a wrong time.** For all marks `b` that differ from the moment `s` by at least `σ` and at most `T'` there is one rate `ω`, so that every clock with enough levels that was set at the start shows `b` at most as strongly as `ε + η + ζ`. -/
theorem tells_apart {σ T' ε : ℝ} (σ0 : 0 < σ) (hT : σ ≤ T') (ε0 : 0 < ε) : ∃ ω > 0, ∃ m₁ : ℕ, 0 < m₁ ∧ ∀ m ≥ m₁, ∀ g : Y →L[ℂ] Y, (∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) → ∀ (T η ζ : ℝ) (x : ℝ → Both m Y), Schrodinger (fun _ => joint m g ω) T η x → Fresh m ω ζ (x 0) → ∀ s ∈ Icc 0 T, ∀ b, σ ≤ |b - s| → |b - s| ≤ T' → ‖hand Y m ω b (x s)‖ ≤ (ε + η + ζ) * ‖x 0‖ := by
  obtain ⟨ω, ω0, m₁, m0, h⟩ := good_clock σ0 hT ε0
  refine ⟨ω, ω0, m₁, m0, fun m hm g self T η ζ x t f s hs b h₁ h₂ => (not_other (m0.trans_le hm).ne' ω0.ne' self t f hs b).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  linarith [h m hm (b - s) h₁ h₂]

end clock

/-! ### The good starts near the size `a₀` -/

/-- Take the good ones out of finitely many. If any bad ones together are at most the part `ε / (1 + ε)` of a weight `c` that `G` has, then the good ones of `G` have at least `c / (1 + ε)`, and any bad ones together are at most `ε` times this. -/
theorem sort_out {X : Type*} {w : X → ℝ} {near good : X → Prop} {G : Finset X} {c ε : ℝ} (ε0 : 0 < ε) (hG : ∀ x ∈ G, near x) (sum : c ≤ ∑ x ∈ G, w x) (bad : ∀ F : Finset X, (∀ x ∈ F, near x ∧ ¬good x) → ∑ x ∈ F, w x ≤ ε / (1 + ε) * c) :
    ∃ G' : Finset X, (∀ x ∈ G', near x ∧ good x) ∧ c / (1 + ε) ≤ ∑ x ∈ G', w x ∧ ∀ F : Finset X, (∀ x ∈ F, near x ∧ ¬good x) → ∑ x ∈ F, w x ≤ ε * ∑ x ∈ G', w x := by
  classical
  have b := bad (G.filter fun x => ¬good x) fun x hx => ⟨hG x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have s := Finset.sum_filter_add_sum_filter_not G good w
  have e : c / (1 + ε) = c - ε / (1 + ε) * c := by field_simp; ring
  have low : c / (1 + ε) ≤ ∑ x ∈ G.filter good, w x := by rw [e]; linarith
  refine ⟨G.filter good, fun x hx => ⟨hG x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩, low, fun F hF => (bad F hF).trans ?_⟩
  calc ε / (1 + ε) * c = ε * (c / (1 + ε)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left low ε0.le

/-- Those in which `Z` sees more than the part `ζ ‖Z‖` have little weight, if `Z` sees little in all together. -/
theorem few_seen {X W W' : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] {Z : W →L[ℂ] W'} {w : X → W} {ζ B : ℝ} (ζ0 : 0 < ζ) (B0 : 0 ≤ B) {F : Finset X} (sees : ∀ x ∈ F, ¬‖Z (w x)‖ ≤ ζ * ‖Z‖ * ‖w x‖) (sum : ∑ x ∈ F, ‖Z (w x)‖ ^ 2 ≤ ‖Z‖ ^ 2 * B) : ∑ x ∈ F, ‖w x‖ ^ 2 ≤ B / ζ ^ 2 := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [Finset.sum_empty]; positivity
  have Z0 : 0 < ‖Z‖ := by
    refine (norm_nonneg Z).lt_of_ne fun h => sees x hx ?_
    have := Z.le_opNorm (w x)
    rw [← h] at this ⊢
    linarith
  have t : ∑ x ∈ F, (ζ * ‖Z‖) ^ 2 * ‖w x‖ ^ 2 ≤ ‖Z‖ ^ 2 * B := (Finset.sum_le_sum fun x hx => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (not_le.mp (sees x hx)).le 2).trans sum
  rw [← Finset.mul_sum, mul_pow, mul_comm (ζ ^ 2), mul_assoc] at t
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact le_of_mul_le_mul_left t (by positivity)

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **Near the size `a₀` nearly all of the state comes from good histories whose starts keep what holds at `a₀`.** The universe is the one of `Allthrough.every_state_at_rest`. `Z` is a question that sees nothing in the state and in its slope at the size `a₀`. Only the starts with sizes within `d` of `a₀` are asked. If `d` is small enough for `ε` and `ζ`, and then `K` is large enough, nearly all of their weight belongs to starts of histories that tell the time of clocks at rest (`Lives`) and in whose first answer `Z` sees at most the part `ζ ‖Z‖`. -/
theorem good_near [CompleteSpace W] (W' : Type*) [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [CompleteSpace W'] {V : (Fin (n + 1) → ℝ) → ℝ} (sV : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) V) {h : ℝ → W →L[ℂ] W} (sh : ContDiff ℝ (2 * (n + 1) + 1 : ℕ) h) (self : ∀ a u v, ⟪h a u, v⟫_ℂ = ⟪u, h a v⟫_ℂ)
    {α α₁ α₂ β₂ β₁ β v C₁ a₀ R₀ R₁ r : ℝ} (v0 : 0 < v) (low : ∀ q, q 0 ∈ Icc α β → v ≤ V q) (rate : ∀ q, q 0 ∈ Icc α β → |hill V q 0| ≤ C₁ * V q) (P Θ : ℝ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (h₀ : a₀ ∈ Ioo α₂ β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1) (hR : R₀ + 2 * (β - α) + 3 + √n * (R₀ + 2 * (β - α) + 7) ≤ R₁)
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε ζ : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < v → 0 < ε → 0 < ζ → ∃ d₀, 0 < d₀ ∧ ∀ d, 0 < d → d ≤ d₀ → ∃ t₀, 0 < t₀ ∧ ∀ τ, 0 < τ → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂,
      Solves univ K metric 0 0 0 0 V (content h) Ψ Ψ₁ Ψ₂ → Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ →
      (0 < amount K a₀ R₀ Ψ Ψ₁ → 0 < ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2) ∧
      ∀ Z : W →L[ℂ] W', (∀ f, Z (Ψ (join a₀ f)) = 0 ∧ Z (Ψ₁ 0 (join a₀ f)) = 0) → ∀ s₀ k₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1) ∧ Lives V h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x) ∧ ‖Z (begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) [])‖ ≤ ζ * ‖Z‖ * ‖begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) []‖) ∧
        c₀ / (1 + ε) * ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
        ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1) ∧ ¬(Lives V h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x) ∧ ‖Z (begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) [])‖ ≤ ζ * ‖Z‖ * ‖begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) []‖)) →
          ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) := by
  classical
  have h₁ : a₀ ∈ Ioo α β := ⟨by linarith [h₀.1], by linarith [h₀.2]⟩
  have D0 : 0 < β - α := by linarith [h₁.1, h₁.2]
  have n0 := Real.sqrt_nonneg n
  obtain ⟨C, flat⟩ := content_flat (sV.of_le (by norm_cast; omega)) (sh.of_le (by norm_cast; omega)) self v0 low rate
  obtain ⟨R, c₁, R0', -, inside, H⟩ := Smallwindow.at_rest (R₁ := R₁) sV sh self v0 low rate P Θ a₁ a₂ (h₀.1.trans h₀.2) b₂ b₁ (Ioo_subset_Icc_self h₁) R0 hr (by nlinarith) even₀ wide
  obtain ⟨c, C', c0, C0, N⟩ := near_starts W' (R₁ := R₁) P Θ flat (a₁.trans a₂).le (b₂.trans b₁).le h₀ R0 hr (r₂ := R₀ + 2 * (β - α) + 4) (by rw [hr]; linarith) (by convert hR using 3; ring) wide R0' inside
  refine ⟨R, c / C', R0', by positivity, fun δ ε ζ δ0 few ε0 ζ0 => ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ε / (1 + ε) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  refine ⟨min (min (1 / 3) (ρ * c * ζ ^ 2 / (2 * C'))) (min ((a₀ - α₂) / 3) ((β₂ - a₀) / 3)), ?_, fun d d0 hd => ?_⟩
  · have := h₀.1; have := h₀.2
    refine lt_min (lt_min (by norm_num) (by positivity)) (lt_min ?_ ?_) <;> linarith
  simp only [le_min_iff] at hd
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := hd
  obtain ⟨K₁, K11, N⟩ := N d d0 (by linarith) (by linarith) (by linarith)
  obtain ⟨t₀, t0, H⟩ := H δ (ρ * c * d / (2 * C')) δ0 few (by positivity)
  refine ⟨t₀, t0, fun τ τ0 => ?_⟩
  obtain ⟨q, p, M, c', A, H⟩ := H τ τ0
  refine ⟨q, p, M, c', A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, H⟩ := H η η0
  refine ⟨max K₀ K₁, K1.trans (le_max_left _ _), fun K hK Ψ Ψ₁ Ψ₂ so st => ⟨fun e0 => ?_, fun Z zero s₀ k₀ => ?_⟩⟩
  · exact (by positivity : 0 < c * (d * amount K a₀ R₀ Ψ Ψ₁)).trans_le (N K ((le_max_right _ _).trans hK) Ψ Ψ₁ Ψ₂ so st 0 0).1.1
  have e0 := amount_nonneg K a₀ R₀ Ψ Ψ₁
  obtain ⟨⟨-, up⟩, ⟨G, hG, sum⟩, all, near⟩ := N K ((le_max_right _ _).trans hK) Ψ Ψ₁ Ψ₂ so st s₀ k₀
  obtain ⟨G', hG', -, rest⟩ := H K ((le_max_left _ _).trans hK) Ψ Ψ₁ Ψ₂ so st s₀ k₀
  have most := all G' fun x hx => (hG' x hx).1
  generalize amount K a₀ R₀ Ψ Ψ₁ = e at *
  have sub : (box (a₀ - d) (a₀ + d) (r + 1) : Set (Fin (n + 1) → ℝ)) ⊆ box α₂ β₂ (r + 1) := box_less (by linarith) (by linarith) le_rfl
  have bad := fun (F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ))) (hF : ∀ x ∈ F, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1) ∧ ¬(Lives V h α₁ β₁ t₀ M₀ δ τ R η q p M c' A K Ψ (start K R s₀ k₀ x) ∧ ‖Z (begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) [])‖ ≤ ζ * ‖Z‖ * ‖begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) []‖)) => show ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε / (1 + ε) * (c * (d * e)) by
    rw [← Finset.sum_filter_add_sum_filter_not F fun x => Lives V h α₁ β₁ t₀ M₀ δ τ R η q p M c' A K Ψ (start K R s₀ k₀ x), ← hρ]
    have one := few_seen (Z := Z) (w := fun x : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) => begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) []) (B := C' * (d ^ 3 * e)) ζ0 (by positivity) (F := F.filter fun x => Lives V h α₁ β₁ t₀ M₀ δ τ R η q p M c' A K Ψ (start K R s₀ k₀ x))
      (fun x hx s => (hF x (Finset.mem_filter.mp hx).1).2 ⟨(Finset.mem_filter.mp hx).2, s⟩)
      (((near _ fun x hx => (hF x (Finset.mem_filter.mp hx).1).1).2 Z zero).trans (le_of_eq (by ring)))
    have two := (rest (F.filter fun x => ¬Lives V h α₁ β₁ t₀ M₀ δ τ R η q p M c' A K Ψ (start K R s₀ k₀ x)) fun x hx => ⟨sub (hF x (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩).trans (mul_le_mul_of_nonneg_left most (by positivity))
    have t₁ : C' * (d ^ 3 * e) / ζ ^ 2 ≤ ρ * (c * (d * e)) / 2 := by
      rw [le_div_iff₀ (by positivity)] at d2
      rw [div_le_iff₀ (by positivity)]
      have s : d ^ 2 ≤ d := by nlinarith
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s C0.le) (by positivity : 0 ≤ d * e)
      have := mul_le_mul_of_nonneg_right d2 (by positivity : 0 ≤ d * e)
      nlinarith
    have t₂ : ρ * c * d / (2 * C') * (C' * e) = ρ * (c * (d * e)) / 2 := by field_simp
    rw [t₂] at two
    have one' : ∑ x ∈ F.filter fun x => Lives V h α₁ β₁ t₀ M₀ δ τ R η q p M c' A K Ψ (start K R s₀ k₀ x), heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ _ := one.trans t₁
    linarith
  obtain ⟨G₂, hG₂, big, rest⟩ := sort_out ε0 hG sum bad
  refine ⟨G₂, hG₂, le_trans ?_ big, rest⟩
  have := mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ c / C' / (1 + ε))
  exact this.trans (le_of_eq (by field_simp))

/-! ### The universe -/

section cosmos
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] {g : Y →L[ℂ] Y}

omit [CompleteSpace Y] in
/-- The first answer along a history is the answer at its start. -/
theorem first_answer {m : ℕ} {V : (Fin (n + 1) → ℝ) → ℝ} {H : Both m Y →L[ℂ] Both m Y} {α₁ β₁ t₀ : ℝ} {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} {δ τ R η : ℝ} {q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ} {c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ} {A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ} {K : ℝ} {Ψ : (Fin (n + 1) → ℝ) → Both m Y} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (τ0 : 0 ≤ τ) (l : Lives V (fun _ => H) α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ z) :
    ∃ j : ℕ, Until V H α₁ β₁ t₀ τ q z j ∧ Schrodinger (fun _ => H) (j * τ) η (answer K R (q j) (p j) (M j) (c j) (A j) Ψ z) ∧ answer K R (q j) (p j) (M j) (c j) (A j) Ψ z 0 = begun K R M₀ Ψ z.1 z.2 [] := by
  obtain ⟨-, t, q', p', y, q0, p0', stays, leaves, long, j, le, lt, same, -, p0, -, m0, c0, a0, time⟩ := l
  have e : answer K R (q j) (p j) (M j) (c j) (A j) Ψ z 0 = beside K R (q j z) (p j z) (M j z) (c j z) (A j z) Ψ 0 [] := by
    simp [answer, told, beside, front]
  refine ⟨j, ⟨t, q', p', y, q0, p0', stays, leaves, long, le, lt, same⟩, time, ?_⟩
  rw [e, begun_is (by rw [same 0 ⟨le_rfl, by positivity⟩, q0]) p0 m0 c0 a0]

/-- **A clock that is set at one size of space tells how long ago the universe had this size.** The universe is the one of `Anystart.every_start_tells_time`. Its other matter is a clock with `m` levels, `ω` apart, and any other system with the bounded energy `g`. They do not act on each other. At the size `a₀` the clock is set to the mark zero: the state there is `e^{i K S}` times the clock at zero beside the rest `y`, and its slope is `i K e^{i K S}` times the clock at zero beside the rest `y₁`. `S`, `y` and `y₁` are any smooth functions of the fields.

Take `d` small enough for `ε` and `ζ`, and then `K` large enough. Exactly one state has this start. Ask it at starts with sizes within `d` of `a₀`. Finitely many good starts `G` carry a fixed part of what the state says there, and any finitely many starts there that are not good have together at most the part `ε` of the weight of `G`. From each start `x` in `G` there is a history of the universe that is followed until just before it leaves the range of sizes. At its start the clock is set up to `ζ`, beside a rest `y₀ x`. At each later moment `s` of this history and for each mark `b`:
1. the rest under the condition that the clock shows `b` is `shown m ω (b - s)` times the rest `y₀ x` moved by its own energy for the time `s`, up to `η + ζ`;
2. so the clock shows the mark `b = s`, the time since the universe had the size `a₀`, up to `η + 2 ζ`;
3. and it shows another mark `b` at most as strongly as `‖shown m ω (b - s)‖ + η + ζ`.
The time is the one of clocks at rest. -/
theorem clock_tells {m : ℕ} (m0 : m ≠ 0) {ω : ℝ} (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) U) (sQ : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) Q) {Λ D L k : ℝ} (U0 : ∀ f, Λ ≤ U f) (Q0 : ∀ f, 0 ≤ Q f) (D0 : 0 ≤ D) (L0 : 0 ≤ L) (Λ0 : 0 < Λ)
    {α α₁ α₂ β₂ β₁ β a₀ R₀ r : ℝ} (bend : k < Real.exp (2 * α) * Λ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (h₀ : a₀ ∈ Ioo α₂ β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1)
    {S : (Fin n → ℝ) → ℝ} {y y₁ : (Fin n → ℝ) → Y} (sS : ContDiff ℝ (2 * n + 2 : ℕ) S) (sy : ContDiff ℝ (2 * n + 2 : ℕ) y) (sy₁ : ContDiff ℝ (2 * n + 2 : ℕ) y₁) (some : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (y f ≠ 0 ∨ y₁ f ≠ 0))
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε ζ : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < Real.exp (4 * α) * (Real.exp (2 * α) * Λ - k) → 0 < ε → 0 < ζ → ∃ d₀, 0 < d₀ ∧ ∀ d, 0 < d → d ≤ d₀ → ∃ t₀, 0 < t₀ ∧ ∀ τ, 0 < τ → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K →
      ∃ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => joint m g ω) Ψ Ψ₁ Ψ₂ ∧
        (∀ f, Ψ (join a₀ f) = Complex.exp (Complex.I * (K * S f : ℝ)) • set m (y f) ∧ Ψ₁ 0 (join a₀ f) = (Complex.I * K) • Complex.exp (Complex.I * (K * S f : ℝ)) • set m (y₁ f)) ∧
        (∀ Ψ' Ψ₁' Ψ₂', Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => joint m g ω) Ψ' Ψ₁' Ψ₂' → (∀ f, Ψ' (join a₀ f) = Ψ (join a₀ f) ∧ Ψ₁' 0 (join a₀ f) = Ψ₁ 0 (join a₀ f)) → Ψ' = Ψ) ∧
        0 < ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ∧
        ∀ s₀ k₀ : Fin (n + 1) → ℝ, ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1)) ∧ c₀ / (1 + ε) * ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
          (∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1) ∧ ¬(Lives (ours U Q D L k) (fun _ => joint m g ω) α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x) ∧ Fresh m ω ζ (begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) []))) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x)) ∧
          ∃ (x₀ : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℝ → Both m Y) (y₀ : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → Y) (j : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℕ), ∀ x ∈ G,
            Until (ours U Q D L k) (joint m g ω) α₁ β₁ t₀ τ q (start K R s₀ k₀ x) (j x) ∧ x₀ x = answer K R (q (j x)) (p (j x)) (M (j x)) (c (j x)) (A (j x)) Ψ (start K R s₀ k₀ x) ∧ ‖x₀ x 0‖ ^ 2 = heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
            ‖x₀ x 0 - set m (y₀ x)‖ ≤ ζ * ‖x₀ x 0‖ ∧
            ∀ s ∈ Icc 0 (j x * τ), (1 - η - 2 * ζ) * ‖x₀ x 0‖ ≤ ‖hand Y m ω s (x₀ x s)‖ ∧
              ∀ b, ‖hand Y m ω b (x₀ x s) - shown m ω (b - s) • (own g self).go s (y₀ x)‖ ≤ (η + ζ) * ‖x₀ x 0‖ ∧ ‖hand Y m ω b (x₀ x s)‖ ≤ (‖shown m ω (b - s)‖ + η + ζ) * ‖x₀ x 0‖ := by
  have mp := Nat.pos_of_ne_zero m0
  have ss : ∀ {u : (Fin n → ℝ) → Y}, ContDiff ℝ (2 * n + 2 : ℕ) u → ContDiff ℝ (2 * n + 2 : ℕ) fun f => set m (u f) := fun h => ((ContinuousLinearMap.restrictScalarsL ℂ Y (Both m Y) ℝ ℝ) (set m)).contDiff.comp h
  have ne : ∀ {u : Y}, u ≠ 0 → set m u ≠ 0 := fun {u} h z => h (norm_eq_zero.mp (by rw [← set_norm mp u, z, norm_zero]))
  have some' : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (set m (y f) ≠ 0 ∨ set m (y₁ f) ≠ 0) := some.imp fun f h => ⟨h.1, h.2.imp ne ne⟩
  have two : ((2 : ℕ) : WithTop ℕ∞) ≤ ((2 * n + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_add_left 2 (2 * n)
  have one : ((1 : ℕ) : WithTop ℕ∞) ≤ ((2 * n + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 2)
  obtain ⟨P, Θ, good⟩ := bounded_start (R₀ := R₀) (sS.of_le two) ((ss sy).of_le two) ((ss sy₁).of_le one) some' (R₀ + 2 * (β - α) + 3 + √n * (R₀ + 2 * (β - α) + 7))
  obtain ⟨v0, low, rate⟩ := ours_positive (β := β) (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) U0 Q0 D0 L0 Λ0 bend
  obtain ⟨R, c₀, R0', c0, H⟩ := good_near (Both m Y) (ours_smooth sU sQ D L k) (h := fun _ => joint m g ω) contDiff_const (fun _ => both_self self m ω) v0 low rate P Θ a₁ a₂ h₀ b₂ b₁ R0 hr le_rfl even₀ wide
  refine ⟨R, c₀, R0', c0, fun δ ε ζ δ0 few ε0 ζ0 => ?_⟩
  obtain ⟨d₀, d0', H⟩ := H δ ε (ζ / 2) δ0 few ε0 (by positivity)
  refine ⟨d₀, d0', fun d d0 hd => ?_⟩
  obtain ⟨t₀, t0, H⟩ := H d d0 hd
  refine ⟨t₀, t0, fun τ τ0 => ?_⟩
  obtain ⟨q, p, M, c, A, H⟩ := H τ τ0
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, H⟩ := H η η0
  refine ⟨K₀, K1, fun K hK => ?_⟩
  have K0' : 0 < K := by linarith
  have K0 : K ≠ 0 := K0'.ne'
  have sV : ContDiff ℝ (2 * n + 2 : ℕ) (ours U Q D L k) := ours_smooth (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) D L k
  have sE : ContDiff ℝ (2 * n + 2 : ℕ) (content (n := n) fun _ => joint m g ω) := content_smooth contDiff_const
  obtain ⟨Ψ, Ψ₁, Ψ₂, so, st⟩ := every_start K0 sV sE a₀ (fast_smooth K sS (ss sy)) ((fast_smooth K sS (ss sy₁)).const_smul (Complex.I * (K : ℂ)))
  have b := good (K1.trans hK) ((same_equation K0).mp so).1 (fun f => (st f).1) fun f => (st f).2
  have full : 0 < amount K a₀ R₀ Ψ Ψ₁ := by
    refine amount_pos K0' (continuousOn_univ.mp so.cont) (fun i => continuousOn_univ.mp (so.cont₁ i)) (some'.imp fun f h => ⟨h.1, h.2.imp (fun h => ?_) fun h => ?_⟩)
    · rw [(st f).1]; exact smul_ne_zero (Complex.exp_ne_zero _) h
    · rw [(st f).2]; exact smul_ne_zero (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast K0)) (smul_ne_zero (Complex.exp_ne_zero _) h)
  obtain ⟨there, H⟩ := H K hK Ψ Ψ₁ Ψ₂ so b
  refine ⟨Ψ, Ψ₁, Ψ₂, so, st, fun Ψ' Ψ₁' Ψ₂' so' st' => (only_one K0 sV.continuous sE.continuous so' so st').1, there full, fun s₀ k₀ => ?_⟩
  have zero : ∀ f, unset Y m ω (Ψ (join a₀ f)) = 0 ∧ unset Y m ω (Ψ₁ 0 (join a₀ f)) = 0 := fun f => by
    have e₁ : Ψ (join a₀ f) = Complex.exp (Complex.I * (K * S f : ℝ)) • set m (y f) := (st f).1
    have e₂ : Ψ₁ 0 (join a₀ f) = (Complex.I * K) • Complex.exp (Complex.I * (K * S f : ℝ)) • set m (y₁ f) := (st f).2
    rw [e₁, e₂, map_smul, map_smul, map_smul, unset_set m0, unset_set m0]
    simp
  obtain ⟨G, hG, sum, rest⟩ := H (unset Y m ω) zero s₀ k₀
  have fresh : ∀ w : Both m Y, ‖unset Y m ω w‖ ≤ ζ / 2 * ‖unset Y m ω‖ * ‖w‖ → Fresh m ω ζ w := fun w h => by
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := mul_le_mul_of_nonneg_left (unset_le (Y := Y) m0 ω0) (by positivity : 0 ≤ ζ / 2)
    linarith
  refine ⟨G, fun x hx => (hG x hx).1, sum, fun F hF => rest F fun x hx => ⟨(hF x hx).1, fun h => (hF x hx).2 ⟨h.1, fresh _ h.2⟩⟩, ?_⟩
  have pick : ∀ x, ∃ j : ℕ, x ∈ G → Until (ours U Q D L k) (joint m g ω) α₁ β₁ t₀ τ q (start K R s₀ k₀ x) j ∧ Schrodinger (fun _ => joint m g ω) (j * τ) η (answer K R (q j) (p j) (M j) (c j) (A j) Ψ (start K R s₀ k₀ x)) ∧ answer K R (q j) (p j) (M j) (c j) (A j) Ψ (start K R s₀ k₀ x) 0 = begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) [] := fun x => by
    by_cases hx : x ∈ G
    · obtain ⟨j, h⟩ := first_answer τ0.le (hG x hx).2.1
      exact ⟨j, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose j hj using pick
  refine ⟨fun x => answer K R (q (j x)) (p (j x)) (M (j x)) (c (j x)) (A (j x)) Ψ (start K R s₀ k₀ x), fun x => hand Y m ω 0 (begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) []), j, fun x hx => ?_⟩
  obtain ⟨u, t, e⟩ := hj x hx
  have f := fresh _ (hG x hx).2.2
  have f' : Fresh m ω ζ (answer K R (q (j x)) (p (j x)) (M (j x)) (c (j x)) (A (j x)) Ψ (start K R s₀ k₀ x) 0) := by rw [e]; exact f
  have near : ‖answer K R (q (j x)) (p (j x)) (M (j x)) (c (j x)) (A (j x)) Ψ (start K R s₀ k₀ x) 0 - set m (hand Y m ω 0 (begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) []))‖ ≤ ζ * ‖answer K R (q (j x)) (p (j x)) (M (j x)) (c (j x)) (A (j x)) Ψ (start K R s₀ k₀ x) 0‖ := by rw [e]; exact f
  have weight : ‖answer K R (q (j x)) (p (j x)) (M (j x)) (c (j x)) (A (j x)) Ψ (start K R s₀ k₀ x) 0‖ ^ 2 = heft K R M₀ Ψ (start K R s₀ k₀ x) := by rw [e]; rfl
  exact ⟨u, rfl, weight, near, fun s hs => ⟨shows_now m0 ω0 self t f' hs, fun b => ⟨since m0 ω0 self t near hs b, not_other m0 ω0 self t f' hs b⟩⟩⟩

end cosmos

#print axioms hand_set
#print axioms unset_at
#print axioms unset_set
#print axioms unset_le
#print axioms since
#print axioms not_other
#print axioms shows_now
#print axioms tells_apart
#print axioms sort_out
#print axioms few_seen
#print axioms good_near
#print axioms first_answer
#print axioms clock_tells
end Clockset
