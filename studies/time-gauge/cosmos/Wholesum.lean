import Clockticks
import Tickslimits

/- **One time for nearly all of the state near one size, with the answers added over all moments of each history.**

`Clockticks.ticks` adds up the answers of a history at the mark `i₀ σ` only over the moments `i σ` with `|i| < N`, which lie within the time `t₀` of the moment zero. Its clock repeats itself after the time `4 π N σ`, and a history can last longer (`Tickslimits.asked_again`). So the question of `ticks` names a window of moments. Here the window is taken away.

**What is proved.** `ticks_whole`. It is `Clockticks.ticks` with the same order of the choices and the same first conclusions (exactly one state, the starts `G` with a fixed part of the weight, each of them tells the time, the other starts have at most the part `ε` of their weight). Two things are different.
The clock is chosen after `σ`, `e` and the longest time `T` of a history (`longest`, from `Clockbothways.across_time`; it depends only on the range of sizes, the potential and `δ`). It shows a mark that is wrong by at least `σ` and at most `T` at most with the strength `e`. So along one history it shows no mark at two moments `i σ`.
The answers of a history at a mark are added over all moments `i σ`, with `i` a whole number, at which the state is followed along this history: from `-(i x * τ)` to `j x * τ`, for each history its own stretch (`whole_asked`). The mark `i₀ σ` can be any mark that lies in the stretches of all histories that are taken together. All marks with `|i₀| < N` do, for all histories of `G`. The sum is what the rests at the starts answer, each moved by its own energy for the time `i₀ σ`, up to the part `e` of the weight, and the clock shows the mark with at least the part `1 - e` of the weight.
So the question names no history and no moment: it is asked at every moment of the grid at which the history is followed.

**What this does not show.** The moments are the multiples of `σ`, counted from the start of each history, and the marks are the same multiples. Nothing is said about an integral over all moments or about marks between them. The last piece of a history at each end, shorter than `τ`, is not followed and not asked. The error of the clock and the error `κ` of the histories have to be small against the number `T / σ + 1` of moments, so for a smaller step the clock needs more levels, the slab has to be thinner and `K` larger. Each history is asked in its own stretch, so a mark beyond `t₀` can be asked only of those histories that last so long. All limits of `Clockticks.ticks` stay: the clock is ideal and is set by hand at the size `a₀`, `t₀` is chosen after `ε`, the starts lie near `a₀`, and the packets are put in. -/
namespace Wholesum
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Anypart Manystarts Manytones Mostof Mostgood Everyfield Fieldlocal Fieldhistories Allthrough Likeours Fieldexists Anystart Clockbeside Clockinside Nearsize Nearstarts Clockset Fieldway Backwards Anydirection Clockback Wholehistory Clockbothways Zeromark Clockticks
open Fieldenergy (join)

universe u
variable {n : ℕ} {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] {m : ℕ} {ω : ℝ} {g : Y →L[ℂ] Y}

/-! ### The moments of one history -/

/-- The whole numbers `i` for which the moment `i σ` lies between `-a` and `b`. -/
noncomputable def moments (σ a b : ℝ) : Finset ℤ := Finset.Icc ⌈-a / σ⌉ ⌊b / σ⌋

theorem mem_moments {σ a b : ℝ} (σ0 : 0 < σ) {i : ℤ} : i ∈ moments σ a b ↔ (i : ℝ) * σ ∈ Icc (-a) b := by
  rw [moments, Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ σ0, le_div_iff₀ σ0, mem_Icc]

/-- A stretch of the length at most `T` holds at most `T / σ + 1` moments. -/
theorem moments_few {σ a b T : ℝ} {J : ℕ} (σ0 : 0 < σ) (len : a + b ≤ T) (cnt : T / σ + 1 ≤ J) : ((moments σ a b).card : ℝ) ≤ J := by
  rw [moments, Int.card_Icc]
  have h₁ : ((⌊b / σ⌋ : ℤ) : ℝ) ≤ b / σ := Int.floor_le _
  have h₂ : -a / σ ≤ ((⌈-a / σ⌉ : ℤ) : ℝ) := Int.le_ceil _
  have h₃ : (a + b) / σ ≤ T / σ := div_le_div_of_nonneg_right len σ0.le
  have e : (a + b) / σ = b / σ - -a / σ := by ring
  have key : ((⌊b / σ⌋ + 1 - ⌈-a / σ⌉ : ℤ) : ℝ) ≤ J := by
    push_cast
    linarith
  rcases le_or_gt (⌊b / σ⌋ + 1 - ⌈-a / σ⌉) 0 with h | h
  · rw [Int.toNat_of_nonpos h]
    simp
  · have c : (((⌊b / σ⌋ + 1 - ⌈-a / σ⌉).toNat : ℤ) : ℝ) = ((⌊b / σ⌋ + 1 - ⌈-a / σ⌉ : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h.le]
    rw [← Int.cast_natCast, c]
    exact key

/-- Two different moments of one stretch are at least `σ` and at most the length of the stretch apart. -/
theorem apart {σ a b : ℝ} (σ0 : 0 < σ) {i i₀ : ℤ} (hi : i ∈ moments σ a b) (h₀ : i₀ ∈ moments σ a b) (ne : i ≠ i₀) : σ ≤ |(i₀ : ℝ) * σ - i * σ| ∧ |(i₀ : ℝ) * σ - i * σ| ≤ a + b := by
  rw [mem_moments σ0] at hi h₀
  have one : (1 : ℝ) ≤ |(i₀ : ℝ) - i| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr ne.symm)
  have e : |(i₀ : ℝ) * σ - i * σ| = |(i₀ : ℝ) - i| * σ := by rw [← sub_mul, abs_mul, abs_of_pos σ0]
  refine ⟨by rw [e]; exact le_mul_of_one_le_left σ0.le one, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · linarith [h₀.2, hi.1]
  · linarith [h₀.1, hi.2]

/-- **The question at the mark, over all moments of the stretch.** `x` is what the state says along a history. The rest is asked with `B` at the mark `mark` at all moments `i σ` between `-a` and `b`, with `i` a whole number, and the answers are added up. -/
noncomputable def whole_asked {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (L : ℝ → W →L[ℂ] Y) (B : Y →L[ℂ] Y) (x : ℝ → W) (σ a b mark : ℝ) : ℝ := ∑ i ∈ moments σ a b, (⟪L mark (x (i * σ)), B (L mark (x (i * σ)))⟫_ℂ).re

omit [CompleteSpace Y] in
/-- **The clock shows the mark.** The weight at the mark `i₀ σ` at all moments of the stretch together is at least the weight at the moment `i₀ σ`. -/
theorem whole_shown {σ a b k : ℝ} {X : ℝ → Both m Y} (k0 : 0 ≤ k) {i₀ : ℤ} (h₀ : i₀ ∈ moments σ a b) (now : k * ‖X 0‖ ≤ ‖hand Y m ω (i₀ * σ) (X (i₀ * σ))‖) : k ^ 2 * ‖X 0‖ ^ 2 ≤ whole_asked (hand Y m ω) (ContinuousLinearMap.id ℂ Y) X σ a b (i₀ * σ) := by
  have sq : ∀ v : Y, (⟪v, (ContinuousLinearMap.id ℂ Y) v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => by
    rw [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [← mul_pow, whole_asked]
  simp only [sq]
  exact (pow_le_pow_left₀ (mul_nonneg k0 (norm_nonneg _)) now 2).trans (Finset.single_le_sum (f := fun i : ℤ => ‖hand Y m ω (i₀ * σ) (X (i * σ))‖ ^ 2) (fun i _ => sq_nonneg _) h₀)

/-! ### The longest time of a history -/

/-- **The longest time of a history** through the range of sizes from `α₁` to `β₁`, in a universe like ours whose potential is at least `exp (4 α) (exp (2 α) Λ - k)` there. It depends on the range, the potential and `δ` only. -/
noncomputable def longest (α α₁ β₁ Λ k δ : ℝ) : ℝ := (β₁ - α₁) / slowest α₁ β₁ (Real.exp (4 * α) * (Real.exp (2 * α) * Λ - k)) δ

theorem longest_pos {α α₁ β₁ Λ k δ : ℝ} (w : α₁ < β₁) (few : Real.exp (3 * (β₁ - α₁)) * δ < Real.exp (4 * α) * (Real.exp (2 * α) * Λ - k)) : 0 < longest α α₁ β₁ Λ k δ := div_pos (sub_pos.mpr w) (slowest_pos few)

/-- One small number for all errors, for `J` moments. -/
theorem some_small {e : ℝ} (e0 : 0 < e) {J : ℕ} (J0 : 0 < J) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 14 * J * κ ≤ e := by
  have J0' : (0 : ℝ) < J := by exact_mod_cast J0
  refine ⟨min (1 / 4) (e / (14 * J)), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  have := min_le_right (1 / 4) (e / (14 * J))
  rwa [le_div_iff₀' (by positivity)] at this

/-! ### One start -/

/-- **One start at the mark `i₀ σ`, over all moments at which its history is followed.** The clock is sharp up to the time `T`, the stretch is at most `T` long, and it holds at most `J` moments. Then the clock shows the mark with nearly the whole weight, and the answers at all moments together are the answer of the rest at the start, moved by its own energy for the time `i₀ σ`. -/
theorem whole_start (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (m0 : 0 < m) {V : (Fin (n + 1) → ℝ) → ℝ} {α₁ β₁ t₀ δ τ R κ e σ T : ℝ} {J : ℕ} (J0 : 0 < J) (σ0 : 0 < σ) (κ0 : 0 < κ) (κ1 : κ ≤ 1 / 4) (hκ : 14 * J * κ ≤ e) (sharp : ∀ u : ℝ, σ ≤ |u| → |u| ≤ T → ‖shown m ω u‖ ≤ κ) (cnt : T / σ + 1 ≤ J)
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} {q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ} {c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ} {A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ}
    {q' p' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {M' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ} {c' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ} {A' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ} {K : ℝ} {Ψ : (Fin (n + 1) → ℝ) → Both m Y} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} {X : ℝ → Both m Y} {y₀ : Y} {Q₀ : ℝ → Fin (n + 1) → ℝ} {i j : ℕ}
    (r : Reads V g self m ω α₁ β₁ t₀ M₀ δ τ R κ κ q p M c A q' p' M' c' A' K Ψ z X y₀ Q₀ i j) (len : i * τ + j * τ ≤ T) {i₀ : ℤ} (h₀ : (i₀ : ℝ) * σ ∈ Icc (-(i * τ)) (j * τ)) :
    (1 - e) * heft K R M₀ Ψ z ≤ whole_asked (hand Y m ω) (ContinuousLinearMap.id ℂ Y) X σ (i * τ) (j * τ) (i₀ * σ) ∧
      ∀ B : Y →L[ℂ] Y, ‖B‖ ≤ 1 → |whole_asked (hand Y m ω) B X σ (i * τ) (j * τ) (i₀ * σ) - (⟪(own g self).go (i₀ * σ) y₀, B ((own g self).go (i₀ * σ) y₀)⟫_ℂ).re| ≤ e * heft K R M₀ Ψ z := by
  obtain ⟨-, -, -, w, f, r⟩ := r
  have mem₀ := (mem_moments σ0).mpr h₀
  obtain ⟨s₁, s₂⟩ := small_error J0 κ0 κ1 hκ
  have few := moments_few σ0 len cnt
  have size : ‖y₀‖ ≤ 2 * ‖X 0‖ := by
    have := norm_sub_norm_le (set m y₀) (X 0)
    rw [set_norm m0, norm_sub_rev] at this
    nlinarith [norm_nonneg (X 0)]
  rw [← w]
  refine ⟨?_, fun B B1 => ?_⟩
  · refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans (whole_shown (k := 1 - κ - 2 * κ) (by linarith) mem₀ (r _ h₀).1)
    nlinarith [sq_nonneg κ]
  · have pairs : ∀ a ∈ moments σ (i * τ) (j * τ), ∀ a₀ ∈ moments σ (i * τ) (j * τ), a ≠ a₀ → ‖shown m ω (a₀ * σ - a * σ)‖ ≤ κ := fun a ha a₀ ha₀ ne => by
      obtain ⟨l, u⟩ := apart σ0 ha ha₀ ne
      exact sharp _ l (u.trans len)
    have all := Tickslimits.any_moments self (κ := κ + κ) m0 pairs size (fun a ha b => ⟨((r _ ((mem_moments σ0).mp ha)).2 b).1, by have := ((r _ ((mem_moments σ0).mp ha)).2 b).2; rwa [add_assoc] at this⟩) mem₀ B1
    refine all.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have J0' : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have : ((moments σ (i * τ) (j * τ)).card : ℝ) * (κ + (κ + κ)) ^ 2 ≤ 2 * J * (κ + (κ + κ)) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith

/-! ### The theorem -/

/-- **One time for nearly all of the state near the size `a₀`, with the answers added over all moments at which a history is followed.** The universe, the start and the order of the choices are those of `Clockticks.ticks`: first `R` and `c₀`, then `δ` and `ε`, then the time `t₀ > 0`, then the number `N` of steps, their length `σ` with `N σ ≤ t₀`, and the error `e`. Then there is a rate `ω` so that every clock with at least `m₁` levels does the following. It shows a mark that is wrong by at least `σ` and at most the longest time `longest` of a history at most with the strength `e`. For every energy `g` of the rest, every slab of a thickness `d ≤ d₀`, every `τ ≤ σ` and every `K ≥ K₀`, exactly one state has the start, and for the starts with sizes within `d` of `a₀`:
1. Finitely many starts `G` carry a fixed part of what the state says there, and each of them tells the time (`Clockticks.Tells`). Its history is followed from the moment `-(i x * τ)` to the moment `j x * τ`. This stretch is at most `longest` long, and it holds all marks `i₀ σ` with `|i₀| < N`.
2. Any finitely many starts there that do not tell the time have together at most the part `ε` of the weight of `G`.
3. Take any of the starts in `G` together, and any mark `i₀ σ`, with `i₀` a whole number, that lies in the stretches of all of them. The clock shows this mark with at least the part `1 - e` of the weight. Ask the rest with any `B` at this mark, at all moments `i σ` of the stretch of each history, with `i` a whole number, and add up the answers. The sum is what the rests at the starts answer, each moved by its own energy for the time `i₀ σ`, up to the part `e` of the weight. -/
theorem ticks_whole {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) U) (sQ : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) Q) {Λ D L k : ℝ} (U0 : ∀ f, Λ ≤ U f) (Q0 : ∀ f, 0 ≤ Q f) (D0 : 0 ≤ D) (L0 : 0 ≤ L) (Λ0 : 0 < Λ)
    {α α₁ α₂ β₂ β₁ β a₀ R₀ r : ℝ} (bend : k < Real.exp (2 * α) * Λ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (h₀ : a₀ ∈ Ioo α₂ β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1)
    {S : (Fin n → ℝ) → ℝ} {y y₁ : (Fin n → ℝ) → Y} (sS : ContDiff ℝ (2 * n + 2 : ℕ) S) (sy : ContDiff ℝ (2 * n + 2 : ℕ) y) (sy₁ : ContDiff ℝ (2 * n + 2 : ℕ) y₁) (some : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (y f ≠ 0 ∨ y₁ f ≠ 0))
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < Real.exp (4 * α) * (Real.exp (2 * α) * Λ - k) → 0 < ε → ∃ t₀, 0 < t₀ ∧
      ∀ N : ℕ, 0 < N → ∀ σ : ℝ, 0 < σ → N * σ ≤ t₀ → ∀ e : ℝ, 0 < e → ∃ ω, 0 < ω ∧ ∃ m₁, 0 < m₁ ∧ ∀ m : ℕ, m₁ ≤ m →
      (∀ u : ℝ, σ ≤ |u| → |u| ≤ longest α α₁ β₁ Λ k δ → ‖shown m ω u‖ ≤ e) ∧
      ∀ (g : Y →L[ℂ] Y) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ), ∃ d₀, 0 < d₀ ∧ ∀ d, 0 < d → d ≤ d₀ → ∀ τ, 0 < τ → τ ≤ σ → ∃ q p M c A q' p' M' c' A', ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K →
      ∃ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => joint m g ω) Ψ Ψ₁ Ψ₂ ∧
        (∀ f, Ψ (join a₀ f) = Complex.exp (Complex.I * (K * S f : ℝ)) • set m (y f) ∧ Ψ₁ 0 (join a₀ f) = (Complex.I * K) • Complex.exp (Complex.I * (K * S f : ℝ)) • set m (y₁ f)) ∧
        (∀ Ψ' Ψ₁' Ψ₂', Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => joint m g ω) Ψ' Ψ₁' Ψ₂' → (∀ f, Ψ' (join a₀ f) = Ψ (join a₀ f) ∧ Ψ₁' 0 (join a₀ f) = Ψ₁ 0 (join a₀ f)) → Ψ' = Ψ) ∧
        0 < ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ∧
        ∀ s₀ k₀ : Fin (n + 1) → ℝ, ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1)) ∧ c₀ / (1 + ε) * ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
          (∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1) ∧ ¬∃ X y₀ Q₀ i j, Tells (ours U Q D L k) g self m ω α₁ β₁ a₀ t₀ M₀ δ τ R e σ N q p M c A q' p' M' c' A' K Ψ (start K R s₀ k₀ x) X y₀ Q₀ i j) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x)) ∧
          ∃ (X : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℝ → Both m Y) (y₀ : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → Y) (Q₀ : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℝ → Fin (n + 1) → ℝ) (i j : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℕ),
            (∀ x ∈ G, Tells (ours U Q D L k) g self m ω α₁ β₁ a₀ t₀ M₀ δ τ R e σ N q p M c A q' p' M' c' A' K Ψ (start K R s₀ k₀ x) (X x) (y₀ x) (Q₀ x) (i x) (j x) ∧ i x * τ + j x * τ ≤ longest α α₁ β₁ Λ k δ ∧
              ∀ i₀ ∈ Finset.Ioo (-(N : ℤ)) N, (i₀ : ℝ) * σ ∈ Icc (-(i x * τ)) (j x * τ)) ∧
            ∀ F ⊆ G, ∀ i₀ : ℤ, (∀ x ∈ F, (i₀ : ℝ) * σ ∈ Icc (-(i x * τ)) (j x * τ)) →
              (1 - e) * ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ∑ x ∈ F, whole_asked (hand Y m ω) (ContinuousLinearMap.id ℂ Y) (X x) σ (i x * τ) (j x * τ) (i₀ * σ) ∧
              ∀ B : Y →L[ℂ] Y, ‖B‖ ≤ 1 → |∑ x ∈ F, whole_asked (hand Y m ω) B (X x) σ (i x * τ) (j x * τ) (i₀ * σ) - ∑ x ∈ F, (⟪(own g self).go (i₀ * σ) (y₀ x), B ((own g self).go (i₀ * σ) (y₀ x))⟫_ℂ).re| ≤ e * ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) := by
  obtain ⟨v0, low, rate⟩ := ours_positive (β := β) (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) U0 Q0 D0 L0 Λ0 bend
  have low' := fun (q : Fin (n + 1) → ℝ) (hq : q 0 ∈ Icc α₁ β₁) => low q ⟨a₁.le.trans hq.1, hq.2.trans b₁.le⟩
  have rate' := fun (q : Fin (n + 1) → ℝ) (hq : q 0 ∈ Icc α₁ β₁) => rate q ⟨a₁.le.trans hq.1, hq.2.trans b₁.le⟩
  have sV : ContDiff ℝ (0 + 3 : ℕ) (ours U Q D L k) := ours_smooth (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) D L k
  have hₐ : a₀ ∈ Icc α₁ β₁ := ⟨a₂.le.trans h₀.1.le, h₀.2.le.trans b₂.le⟩
  obtain ⟨R, c₀, R0', c0, H⟩ := Nearclock.clock_both sU sQ U0 Q0 D0 L0 Λ0 bend a₁ a₂ h₀ b₂ b₁ R0 hr sS sy sy₁ some even₀ wide
  refine ⟨R, c₀, R0', c0, fun δ ε δ0 few ε0 => ?_⟩
  obtain ⟨t₀, t0, H⟩ := H δ ε δ0 few ε0
  refine ⟨t₀, t0, fun N N0 σ σ0 hN e e0 => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T, T = longest α α₁ β₁ Λ k δ := ⟨_, rfl⟩
  rw [← hT]
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈T / σ⌉₊ + 1 := ⟨_, rfl⟩
  have J0 : 0 < J := by rw [hJ]; exact Nat.succ_pos _
  have cnt : T / σ + 1 ≤ J := by
    rw [hJ]
    push_cast
    linarith [Nat.le_ceil (T / σ)]
  obtain ⟨κ, κ0, κ1, hκ⟩ := some_small e0 J0
  have hκ' := (small_error J0 κ0 κ1 hκ).2
  obtain ⟨ω, ω0, m₁, m10, sharp⟩ := good_clock σ0 (le_max_left σ T) κ0
  refine ⟨ω, ω0, m₁, m10, fun m hm => ?_⟩
  have sharp' : ∀ u : ℝ, σ ≤ |u| → |u| ≤ T → ‖shown m ω u‖ ≤ κ := fun u l h => sharp m hm u l (h.trans (le_max_right σ T))
  refine ⟨fun u l h => (sharp' u l h).trans (by linarith), fun g self => ?_⟩
  have mp : 0 < m := m10.trans_le hm
  obtain ⟨d₀, d0', H⟩ := H m mp.ne' ω ω0.ne' g self κ κ0
  have slow := slowest_pos few
  refine ⟨min d₀ (e * σ * slowest α₁ β₁ _ δ), lt_min d0' (by positivity), fun d d0 hd τ τ0 hτ => ?_⟩
  have hd' := (div_le_iff₀ slow).mpr (hd.trans (min_le_right _ _))
  obtain ⟨q, p, M, c, A, q', p', M', c', A', H⟩ := H d d0 (hd.trans (min_le_left _ _)) τ τ0
  obtain ⟨K₀, K1, H⟩ := H κ κ0
  refine ⟨q, p, M, c, A, q', p', M', c', A', K₀, K1, fun K hK => ?_⟩
  obtain ⟨Ψ, Ψ₁, Ψ₂, so, st, one, there, H⟩ := H K hK
  refine ⟨Ψ, Ψ₁, Ψ₂, so, st, one, there, fun s₀ k₀ => ?_⟩
  obtain ⟨G, hG, sum, rest, X, y₀, Q₀, i, j, said⟩ := H s₀ k₀
  have near : ∀ x : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ), spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1) → |spot K s₀ x.1 0 - a₀| ≤ d := fun x hx => within hx.1
  have len : ∀ x ∈ G, i x * τ + j x * τ ≤ T := fun x hx => by
    obtain ⟨a, -⟩ := said x hx
    rw [hT]
    exact across_time sV v0 low' rate' few a
  have told := fun x hx => tells self sV v0 low' rate' few hₐ κ0 hκ' hN hτ hd' (near x (hG x hx)) (said x hx)
  refine ⟨G, hG, sum, fun F hF => rest F fun x hx => ⟨(hF x hx).1, fun good => (hF x hx).2 ?_⟩, X, y₀, Q₀, i, j, fun x hx => ⟨told x hx, len x hx, fun i₀ hi₀ => ?_⟩, fun F hF i₀ hi₀ => ?_⟩
  · obtain ⟨X, y₀, Q₀, i, j, said⟩ := reads mp.ne' ω0.ne' self sV v0 low' rate' few τ0.le good.1 good.2
    exact ⟨X, y₀, Q₀, i, j, tells self sV v0 low' rate' few hₐ κ0 hκ' hN hτ hd' (near x (hF x hx).1) said⟩
  · obtain ⟨-, l₁, l₂, -⟩ := told x hx
    exact inside σ0 l₁ l₂ hi₀
  · have each := fun x hx => whole_start self mp J0 σ0 κ0 κ1 hκ sharp' cnt (said x (hF hx)) (len x (hF hx)) (hi₀ x hx)
    refine ⟨?_, fun B B1 => ?_⟩
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x hx => (each x hx).1
    · rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => (each x hx).2 B B1)

#print axioms mem_moments
#print axioms moments_few
#print axioms apart
#print axioms whole_shown
#print axioms longest_pos
#print axioms some_small
#print axioms whole_start
#print axioms ticks_whole
end Wholesum
