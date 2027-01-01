import Anydirection
import Clockback
import Wholehistory

/- **A clock that is set at one size of space tells the time before and after, along whole histories.**

In `Clockset` each history is followed only in one direction, from a start near the size `a₀` until the size of space leaves a range. So each history is cut in half. Here each history is followed in both directions from the same start.

**What is proved.**
1. `near_both`: nearly all of what a state says at starts with sizes near `a₀` comes from starts that tell time both forward and backward (`Bothways`). The start, its weight and its window are the same for both directions.
2. `reads`: through each such start there is one history of the universe, which goes from one end of the range of sizes to the other. Space grows all the time or shrinks all the time. If the clock is set at the start, it shows the mark `s` at each moment `s` of this history, also at the negative ones (`Reads`).
3. `clock_both`: the theorem of `Clockset.clock_tells` for whole histories.
4. `across_size`: each size in the range belongs to exactly one moment of such a history, and Friedmann's equation says how the size changes with the moment. So the mark that the clock shows and the size of space belong together along each history.
5. `across_time`: no history is longer than a time that is given. So a clock can be chosen that shows no mark twice along a history.

**What this does not show.**
* That the clock is set at the size `a₀` is put in by hand, as in `Clockset`. It is a condition on the start of the state.
* Only starts with sizes within `d` of `a₀` are counted. A history that is found from a start at another size is not counted with its own weight. Each history that crosses the range passes each size once, so it has a place near `a₀` too; but it is not shown that what the state says at the far start is then the same as what it says through the packet from the start near `a₀`.
* At each end of the range less than one step `τ` of the history is missing. The moment zero is the one with the size `a₀` only up to `d`.
* The packets that go forward and those that go backward are two families. They agree at the start.
* The clock is ideal, and it repeats itself after the time `2 π / ω`. It tells before from after only if the whole history is shorter than this. `across_time` gives a longest time, so such an `ω` can be chosen; `clock_both` does not ask for it.
* Histories in which space grows and those in which it shrinks are both counted, and nothing chooses between them. -/
namespace Clockbothways
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Anypart Manystarts Manytones Mostof Mostgood Everyfield Fieldlocal Fieldhistories Allthrough Likeours Fieldexists Anystart Clockbeside Clockinside Nearsize Nearstarts Clockset Fieldway Backwards Anydirection Clockback Wholehistory
open Fieldenergy (join)

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **A start that tells time in both directions.** Forward it is one of `Allthrough.Lives`, with the packets `q p M c A`. Backward it is one of `Backwards.Alive`, with the packets `q' p' M' c' A'`. -/
def Bothways (V : (Fin (n + 1) → ℝ) → ℝ) (h : ℝ → W →L[ℂ] W) (α₁ β₁ t₀ : ℝ) (M₀ : Fin (n + 1) → Fin (n + 1) → ℂ) (δ τ R η : ℝ) (q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ) (M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ) (c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ) (A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ)
    (q' p' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ) (M' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ) (c' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ) (A' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ) (K : ℝ) (Ψ : (Fin (n + 1) → ℝ) → W) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) : Prop :=
  Lives V h α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ z ∧ Alive (-1) V h α₁ β₁ t₀ M₀ δ τ R η q' p' M' c' A' K Ψ z

/-- Each of finitely many is of the first kind that is bad, or of the second, or good. So the sum is at most the sum of the three bounds. -/
theorem three_kinds {X : Type*} {w : X → ℝ} (P Q : X → Prop) (F : Finset X) {a b c : ℝ} (one : ∀ S ⊆ F, (∀ x ∈ S, ¬P x) → ∑ x ∈ S, w x ≤ a) (two : ∀ S ⊆ F, (∀ x ∈ S, ¬Q x) → ∑ x ∈ S, w x ≤ b) (three : ∀ S ⊆ F, (∀ x ∈ S, P x ∧ Q x) → ∑ x ∈ S, w x ≤ c) : ∑ x ∈ F, w x ≤ a + b + c := by
  classical
  have h₁ := one (F.filter fun x => ¬P x) (Finset.filter_subset _ _) fun x hx => (Finset.mem_filter.mp hx).2
  have h₂ := two ((F.filter P).filter fun x => ¬Q x) ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) fun x hx => (Finset.mem_filter.mp hx).2
  have h₃ := three ((F.filter P).filter Q) ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) fun x hx => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2, (Finset.mem_filter.mp hx).2⟩
  rw [← Finset.sum_filter_add_sum_filter_not F P, ← Finset.sum_filter_add_sum_filter_not (F.filter P) Q]
  linarith

/-- The share of the starts in which something is seen that is not there at `a₀`, for small `d`. -/
theorem small_share {c C' ρ ζ d e : ℝ} (C0 : 0 < C') (ζ0 : 0 < ζ) (d0 : 0 < d) (d1 : d ≤ 1) (e0 : 0 ≤ e) (d2 : d ≤ ρ * c * ζ ^ 2 / (2 * C')) : C' * (d ^ 3 * e) / ζ ^ 2 ≤ ρ * (c * (d * e)) / 2 := by
  rw [le_div_iff₀ (by positivity)] at d2
  rw [div_le_iff₀ (by positivity)]
  have s : d ^ 2 ≤ d := by nlinarith
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s C0.le) (by positivity : 0 ≤ d * e)
  have := mul_le_mul_of_nonneg_right d2 (by positivity : 0 ≤ d * e)
  nlinarith

/-- **Near the size `a₀` nearly all of the state comes from starts that are good in both directions.** As `Clockset.good_near`. Each start that is counted tells the time of clocks at rest forward and backward (`Bothways`), from the same place with the same momentum and the same weight. And `Z`, which sees nothing at the size `a₀`, sees at most the part `ζ ‖Z‖` in the answer at the start. -/
theorem near_both [CompleteSpace W] (W' : Type*) [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [CompleteSpace W'] {V : (Fin (n + 1) → ℝ) → ℝ} (sV : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) V) {h : ℝ → W →L[ℂ] W} (sh : ContDiff ℝ (2 * (n + 1) + 1 : ℕ) h) (self : ∀ a u v, ⟪h a u, v⟫_ℂ = ⟪u, h a v⟫_ℂ)
    {α α₁ α₂ β₂ β₁ β v C₁ a₀ R₀ R₁ r : ℝ} (v0 : 0 < v) (low : ∀ q, q 0 ∈ Icc α β → v ≤ V q) (rate : ∀ q, q 0 ∈ Icc α β → |hill V q 0| ≤ C₁ * V q) (P Θ : ℝ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (h₀ : a₀ ∈ Ioo α₂ β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1) (hR : R₀ + 2 * (β - α) + 3 + √n * (R₀ + 2 * (β - α) + 7) ≤ R₁)
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε ζ : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < v → 0 < ε → 0 < ζ → ∃ d₀, 0 < d₀ ∧ ∀ d, 0 < d → d ≤ d₀ → ∃ t₀, 0 < t₀ ∧ ∀ τ, 0 < τ → ∃ q p M c A q' p' M' c' A', ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂,
      Solves univ K metric 0 0 0 0 V (content h) Ψ Ψ₁ Ψ₂ → Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ →
      (0 < amount K a₀ R₀ Ψ Ψ₁ → 0 < ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2) ∧
      ∀ Z : W →L[ℂ] W', (∀ f, Z (Ψ (join a₀ f)) = 0 ∧ Z (Ψ₁ 0 (join a₀ f)) = 0) → ∀ s₀ k₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1) ∧ Bothways V h α₁ β₁ t₀ M₀ δ τ R η q p M c A q' p' M' c' A' K Ψ (start K R s₀ k₀ x) ∧ ‖Z (begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) [])‖ ≤ ζ * ‖Z‖ * ‖begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) []‖) ∧
        c₀ / (1 + ε) * ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
        ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1) ∧ ¬(Bothways V h α₁ β₁ t₀ M₀ δ τ R η q p M c A q' p' M' c' A' K Ψ (start K R s₀ k₀ x) ∧ ‖Z (begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) [])‖ ≤ ζ * ‖Z‖ * ‖begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) []‖)) →
          ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) := by
  have h₁ : a₀ ∈ Ioo α β := ⟨by linarith [h₀.1], by linarith [h₀.2]⟩
  have D0 : 0 < β - α := by linarith [h₁.1, h₁.2]
  have n0 := Real.sqrt_nonneg n
  obtain ⟨C, flat⟩ := content_flat (sV.of_le (by norm_cast; omega)) (sh.of_le (by norm_cast; omega)) self v0 low rate
  obtain ⟨R, R0', hR'⟩ := some_window (n := n) (r' := r + 1 + (β₁ - α₁) + 1) (r₂ := R₀ + 2 * (β - α) + 4) a₁ b₁ (by rw [hr]; linarith)
  have inside : (Metric.cthickening R (box α₂ β₂ (r + 1)) : Set (Fin (n + 1) → ℝ)) ⊆ box α β (R₀ + 2 * (β - α) + 4) :=
    (Metric.cthickening_subset_of_subset R (box_less a₂.le b₂.le (by linarith [h₀.1, h₀.2]))).trans (hR'.trans (room_box _ _ _))
  obtain ⟨_, -, H⟩ := at_rest_any (R₁ := R₁) sV sh self v0 low rate P Θ a₁ a₂ (h₀.1.trans h₀.2) b₂ b₁ (Ioo_subset_Icc_self h₁) R0 hr (by nlinarith) even₀ wide (.inl rfl) R0' hR'
  obtain ⟨_, -, H'⟩ := at_rest_any (R₁ := R₁) sV sh self v0 low rate P Θ a₁ a₂ (h₀.1.trans h₀.2) b₂ b₁ (Ioo_subset_Icc_self h₁) R0 hr (by nlinarith) even₀ wide (.inr rfl) R0' hR'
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
  obtain ⟨t₁, t10, H⟩ := H δ (ρ * c * d / (4 * C')) δ0 few (by positivity)
  obtain ⟨t₂, t20, H'⟩ := H' δ (ρ * c * d / (4 * C')) δ0 few (by positivity)
  refine ⟨min t₁ t₂, lt_min t10 t20, fun τ τ0 => ?_⟩
  obtain ⟨q, p, M, c', A, H⟩ := H τ τ0
  obtain ⟨q', p', M', c'', A', H'⟩ := H' τ τ0
  refine ⟨q, p, M, c', A, q', p', M', c'', A', fun η η0 => ?_⟩
  obtain ⟨K₀, K1, H⟩ := H η η0
  obtain ⟨K₂, K2, H'⟩ := H' η η0
  refine ⟨max (max K₀ K₂) K₁, K1.trans ((le_max_left _ _).trans (le_max_left _ _)), fun K hK Ψ Ψ₁ Ψ₂ so st => ?_⟩
  have k₀ : K₀ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have k₂ : K₂ ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have k₁ : K₁ ≤ K := (le_max_right _ _).trans hK
  refine ⟨fun e0 => ?_, fun Z zero s₀ k₀' => ?_⟩
  · exact (by positivity : 0 < c * (d * amount K a₀ R₀ Ψ Ψ₁)).trans_le (N K k₁ Ψ Ψ₁ Ψ₂ so st 0 0).1.1
  have e0 := amount_nonneg K a₀ R₀ Ψ Ψ₁
  obtain ⟨⟨-, up⟩, ⟨G, hG, sum⟩, all, near⟩ := N K k₁ Ψ Ψ₁ Ψ₂ so st s₀ k₀'
  obtain ⟨G₁, hG₁, -, rest₁⟩ := H K k₀ Ψ Ψ₁ Ψ₂ so st s₀ k₀'
  obtain ⟨G₂, hG₂, -, rest₂⟩ := H' K k₂ Ψ Ψ₁ Ψ₂ so st s₀ k₀'
  have most₁ := all G₁ fun x hx => (hG₁ x hx).1
  have most₂ := all G₂ fun x hx => (hG₂ x hx).1
  generalize amount K a₀ R₀ Ψ Ψ₁ = e at *
  have sub : (box (a₀ - d) (a₀ + d) (r + 1) : Set (Fin (n + 1) → ℝ)) ⊆ box α₂ β₂ (r + 1) := box_less (by linarith) (by linarith) le_rfl
  have quarter : ρ * c * d / (4 * C') * (C' * e) = ρ * (c * (d * e)) / 4 := by field_simp
  have share : C' * (d ^ 3 * e) / ζ ^ 2 ≤ ρ * (c * (d * e)) / 2 := small_share C0 ζ0 d0 (by linarith) e0 d2
  obtain ⟨G', hG', big, rest⟩ := sort_out (w := fun x => heft K R M₀ Ψ (start K R s₀ k₀' x)) (near := fun x => spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1))
    (good := fun x => Bothways V h α₁ β₁ (min t₁ t₂) M₀ δ τ R η q p M c' A q' p' M' c'' A' K Ψ (start K R s₀ k₀' x) ∧ ‖Z (begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀' x.2) [])‖ ≤ ζ * ‖Z‖ * ‖begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀' x.2) []‖) ε0 hG sum fun F hF => by
      rw [← hρ]
      refine (three_kinds (w := fun x => heft K R M₀ Ψ (start K R s₀ k₀' x)) (fun x => Alive 1 V h α₁ β₁ t₁ M₀ δ τ R η q p M c' A K Ψ (start K R s₀ k₀' x)) (fun x => Alive (-1) V h α₁ β₁ t₂ M₀ δ τ R η q' p' M' c'' A' K Ψ (start K R s₀ k₀' x)) F
        (a := ρ * (c * (d * e)) / 4) (b := ρ * (c * (d * e)) / 4) (c := ρ * (c * (d * e)) / 2) (fun S hS bad => ?_) (fun S hS bad => ?_) fun S hS good => ?_).trans (le_of_eq (by ring))
      · exact (rest₁ S fun x hx => ⟨sub (hF x (hS hx)).1, bad x hx⟩).trans ((mul_le_mul_of_nonneg_left most₁ (by positivity)).trans_eq quarter)
      · exact (rest₂ S fun x hx => ⟨sub (hF x (hS hx)).1, bad x hx⟩).trans ((mul_le_mul_of_nonneg_left most₂ (by positivity)).trans_eq quarter)
      · exact (few_seen (Z := Z) (w := fun x : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) => begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀' x.2) []) (B := C' * (d ^ 3 * e)) ζ0 (by positivity) (F := S)
          (fun x hx s => (hF x (hS hx)).2 ⟨⟨alive_forward.mp ((good x hx).1.less (min_le_left _ _)), (good x hx).2.less (min_le_right _ _)⟩, s⟩)
          (((near _ fun x hx => (hF x (hS hx)).1).2 Z zero).trans (le_of_eq (by ring)))).trans share
  refine ⟨G', hG', le_trans ?_ big, rest⟩
  have := mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ c / C' / (1 + ε))
  exact this.trans (le_of_eq (by field_simp))

/-! ### One whole history and the clock along it -/

/-- **The whole history through the start `z` is followed for `i` steps back and for `j` steps on.** It is one history `Q₀` of the universe with the content `H`. It crosses the range of sizes from `α₁` to `β₁`, from the moment `-u` to the moment `t`, and both are at least `t₀` away from zero. The steps end less than one step before its two ends. The packets `q` go along it from the moment zero on, and the packets `q'` go along it backward. Hamilton's rule is true at the start up to `δ`. -/
def Across (V : (Fin (n + 1) → ℝ) → ℝ) (H : W →L[ℂ] W) (α₁ β₁ t₀ τ δ : ℝ) (q q' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) (i j : ℕ) (Q₀ : ℝ → Fin (n + 1) → ℝ) : Prop :=
  |-(z.2 0) ^ 2 + ∑ x : Fin n, z.2 x.succ ^ 2 + V z.1| ≤ δ ∧
  ∃ u t P₀, Crosses V (content fun _ => H) proper α₁ β₁ u t z Q₀ P₀ ∧ t₀ ≤ u ∧ t₀ ≤ t ∧ i * τ ≤ u ∧ u < (i + 1) * τ ∧ j * τ ≤ t ∧ t < (j + 1) * τ ∧
    (∀ s ∈ Icc 0 (j * τ), q j z s = Q₀ s) ∧ ∀ s ∈ Icc 0 (i * τ), q' i z s = Q₀ (-s)

/-- The lapse of clocks at rest and a potential with these bounds meet what `Fieldhistories` asks. -/
theorem rest_tame {V : (Fin (n + 1) → ℝ) → ℝ} {α₁ β₁ v C₁ : ℝ} (v0 : 0 < v) (low : ∀ q, q 0 ∈ Icc α₁ β₁ → v ≤ V q) (rate : ∀ q, q 0 ∈ Icc α₁ β₁ → |hill V q 0| ≤ C₁ * V q) : Fieldhistories.Tame V proper α₁ β₁ v (max C₁ 6) (Real.exp (3 * (β₁ - α₁))) :=
  have r := Fieldhistories.relativity_tame (n := n) (fun _ => ∅) one_pos 0 α₁ β₁
  ⟨low, fun q hq => (rate q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (v0.le.trans (low q hq))), r.pos, r.pace, fun q hq => (r.lapse q hq).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (r.pos q hq).le)⟩

/-- **The size and the moment belong together** along such a history. Each size in the range belongs to exactly one moment, and the size changes with the moment as Friedmann's equation says. The number `d` acts like a small amount of matter at rest. -/
theorem across_size {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ (3 : ℕ) U) (sQ : ContDiff ℝ (3 : ℕ) Q) {D L k : ℝ} {H : W →L[ℂ] W} {α₁ β₁ t₀ τ δ : ℝ} {q q' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} {i j : ℕ} {Q₀ : ℝ → Fin (n + 1) → ℝ} (a : Across (ours U Q D L k) H α₁ β₁ t₀ τ δ q q' z i j Q₀) :
    ∃ u t P₀, Crosses (ours U Q D L k) (content fun _ => H) proper α₁ β₁ u t z Q₀ P₀ ∧ i * τ ≤ u ∧ u < (i + 1) * τ ∧ j * τ ≤ t ∧ t < (j + 1) * τ ∧ (∀ a ∈ Icc α₁ β₁, ∃! s, s ∈ Icc (-u) t ∧ Q₀ s 0 = a) ∧
      ∃ d : ℝ, |d| ≤ Real.exp (-(3 * z.1 0)) * δ ∧ ∀ s ∈ Icc (-u) t, ∃ v, HasDerivAt (fun s => Q₀ s 0) v s ∧ v ^ 2 = Real.exp (-(6 * Q₀ s 0)) * ∑ x : Fin n, P₀ s x.succ ^ 2 + U (fields (Q₀ s)) + Real.exp (-(2 * Q₀ s 0)) * (Q (fields (Q₀ s)) - k) + Real.exp (-(3 * Q₀ s 0)) * (D + d) + Real.exp (-(4 * Q₀ s 0)) * L := by
  obtain ⟨rule, u, t, P₀, y, -, -, h₁, h₂, h₃, h₄, -⟩ := a
  exact ⟨u, t, P₀, y, h₁, h₂, h₃, h₄, fun a ha => each_size (m := 0) (ours_smooth sU sQ D L k) (content_smooth contDiff_const) proper_smooth y ha, friedmann_whole sU sQ D L k contDiff_const y rule⟩

/-- **No history is longer than a time that is known before the clock is made.** `v` is a lower bound for the energy of the fields in the range of sizes. All steps together, back and on, take at most the time given here. It depends neither on the start nor on `K`, `τ` or the state. So a clock that repeats itself only after a longer time, `2 π / ω`, shows no mark twice along a history. -/
theorem across_time {V : (Fin (n + 1) → ℝ) → ℝ} (sV : ContDiff ℝ (0 + 3 : ℕ) V) {H : W →L[ℂ] W} {α₁ β₁ t₀ v C₁ τ δ : ℝ} (v0 : 0 < v) (low : ∀ q, q 0 ∈ Icc α₁ β₁ → v ≤ V q) (rate : ∀ q, q 0 ∈ Icc α₁ β₁ → |hill V q 0| ≤ C₁ * V q) (few : Real.exp (3 * (β₁ - α₁)) * δ < v)
    {q q' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} {i j : ℕ} {Q₀ : ℝ → Fin (n + 1) → ℝ} (a : Across V H α₁ β₁ t₀ τ δ q q' z i j Q₀) : i * τ + j * τ ≤ (β₁ - α₁) / (Real.exp (-(3 * β₁)) * √(v - Real.exp (3 * (β₁ - α₁)) * δ)) := by
  obtain ⟨rule, u, t, P₀, y, -, -, h₁, -, h₂, -⟩ := a
  have h := crossing_time (m := 0) sV (content_smooth contDiff_const) proper_smooth (rest_tame v0 low rate) few y rule
  have e : least (proper (n := n)) α₁ v (Real.exp (3 * (β₁ - α₁))) δ = Real.exp (-(3 * β₁)) * √(v - Real.exp (3 * (β₁ - α₁)) * δ) := by
    rw [least, proper, ← Real.exp_sub]
    congr 2
    ring
  rw [e] at h
  linarith

section cosmos
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] {g : Y →L[ℂ] Y}

/-- **What the clock shows along the whole history through the start `z`.** `X s` is what the state says at the moment `s`: forward through the packets `q p M c A`, backward through `q' p' M' c' A'`. At the moment zero the clock is set beside the rest `y₀`, up to `ζ`. At each moment `s` the clock shows `s`. -/
def Reads (V : (Fin (n + 1) → ℝ) → ℝ) (g : Y →L[ℂ] Y) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (m : ℕ) (ω α₁ β₁ t₀ : ℝ) (M₀ : Fin (n + 1) → Fin (n + 1) → ℂ) (δ τ R η ζ : ℝ) (q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ) (M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ) (c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ) (A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ)
    (q' p' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ) (M' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ) (c' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ) (A' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ) (K : ℝ) (Ψ : (Fin (n + 1) → ℝ) → Both m Y) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) (X : ℝ → Both m Y) (y₀ : Y) (Q₀ : ℝ → Fin (n + 1) → ℝ) (i j : ℕ) : Prop :=
  Across V (joint m g ω) α₁ β₁ t₀ τ δ q q' z i j Q₀ ∧
  (∀ s ∈ Icc 0 (j * τ), X s = answer K R (q j) (p j) (M j) (c j) (A j) Ψ z s) ∧ (∀ s ∈ Icc 0 (i * τ), X (-s) = answer K R (q' i) (p' i) (M' i) (c' i) (A' i) Ψ z s) ∧
  ‖X 0‖ ^ 2 = heft K R M₀ Ψ z ∧ ‖X 0 - set m y₀‖ ≤ ζ * ‖X 0‖ ∧
  ∀ s ∈ Icc (-(i * τ)) (j * τ), (1 - η - 2 * ζ) * ‖X 0‖ ≤ ‖hand Y m ω s (X s)‖ ∧
    ∀ b, ‖hand Y m ω b (X s) - shown m ω (b - s) • (own g self).go s y₀‖ ≤ (η + ζ) * ‖X 0‖ ∧ ‖hand Y m ω b (X s)‖ ≤ (‖shown m ω (b - s)‖ + η + ζ) * ‖X 0‖

/-- **The clock along the two halves of a history.** `x` obeys Schrödinger's equation of clock and rest from the start on, and `x'` obeys it backward. They agree at the start, and there the clock is set up to `ζ`. Then at each moment `s` of the joined history the clock shows `s`. -/
theorem two_halves {m : ℕ} (m0 : m ≠ 0) {ω : ℝ} (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {T T' η ζ : ℝ} {x x' : ℝ → Both m Y} (t : Schrodinger (fun _ => joint m g ω) T η x) (t' : Schrodinger (fun _ => -joint m g ω) T' η x') (e : x 0 = x' 0) (f : Fresh m ω ζ (x 0)) {s : ℝ} (hs : s ∈ Icc (-T') T) :
    (1 - η - 2 * ζ) * ‖x 0‖ ≤ ‖hand Y m ω s (glue x x' s)‖ ∧ ∀ b, ‖hand Y m ω b (glue x x' s) - shown m ω (b - s) • (own g self).go s (hand Y m ω 0 (x 0))‖ ≤ (η + ζ) * ‖x 0‖ ∧ ‖hand Y m ω b (glue x x' s)‖ ≤ (‖shown m ω (b - s)‖ + η + ζ) * ‖x 0‖ := by
  rcases le_total 0 s with h | h
  · rw [glue_after _ _ h]
    exact ⟨shows_now m0 ω0 self t f ⟨h, hs.2⟩, fun b => ⟨since m0 ω0 self t f ⟨h, hs.2⟩ b, not_other m0 ω0 self t f ⟨h, hs.2⟩ b⟩⟩
  · have i : -s ∈ Icc 0 T' := ⟨by linarith, by linarith [hs.1]⟩
    have a := glue_before e i.1
    rw [neg_neg] at a
    rw [a, e]
    rw [e] at f
    have h₁ := shows_back m0 ω0 self t' f i
    have h₂ := fun b => since_back m0 ω0 self t' f i b
    have h₃ := fun b => not_other_back m0 ω0 self t' f i b
    simp only [neg_neg, ← sub_eq_add_neg] at h₁ h₂ h₃
    exact ⟨h₁, fun b => ⟨h₂ b, h₃ b⟩⟩

omit [CompleteSpace Y] in
/-- The first answer backward is the answer at the start. -/
theorem first_back {m : ℕ} {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} {K R : ℝ} {q p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {M : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ} {c : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ} {A : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ} {Ψ : (Fin (n + 1) → ℝ) → Both m Y} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (q0 : q z 0 = z.1) (p0 : p z 0 = z.2) (m0 : M z 0 = M₀) (c0 : c z 0 = 1) (a0 : A z 0 = 0) : answer K R q p M c A Ψ z 0 = begun K R M₀ Ψ z.1 z.2 [] := by
  rw [answer, ← beside_nil, begun_is q0 p0 m0 c0 a0]

/-- **Through each good start there is one whole history, and the clock shows its moments.** The start tells time in both directions, and the clock is set there up to `ζ`. Then the two histories are one history that crosses the range of sizes, and at each of its moments `s`, before the start and after it, the clock shows `s`. -/
theorem reads {m : ℕ} (m0 : m ≠ 0) {ω : ℝ} (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {V : (Fin (n + 1) → ℝ) → ℝ} (sV : ContDiff ℝ (0 + 3 : ℕ) V) {α₁ β₁ t₀ v C₁ δ τ R η ζ : ℝ} (v0 : 0 < v) (low : ∀ q, q 0 ∈ Icc α₁ β₁ → v ≤ V q) (rate : ∀ q, q 0 ∈ Icc α₁ β₁ → |hill V q 0| ≤ C₁ * V q) (few : Real.exp (3 * (β₁ - α₁)) * δ < v) (τ0 : 0 ≤ τ)
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} {q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ} {c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ} {A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ}
    {q' p' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {M' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ} {c' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ} {A' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ} {K : ℝ} {Ψ : (Fin (n + 1) → ℝ) → Both m Y} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)}
    (l : Bothways V (fun _ => joint m g ω) α₁ β₁ t₀ M₀ δ τ R η q p M c A q' p' M' c' A' K Ψ z) (f : Fresh m ω ζ (begun K R M₀ Ψ z.1 z.2 [])) : ∃ X y₀ Q₀ i j, Reads V g self m ω α₁ β₁ t₀ M₀ δ τ R η ζ q p M c A q' p' M' c' A' K Ψ z X y₀ Q₀ i j := by
  obtain ⟨⟨rule, t, q₁, p₁, y₁, q₁0, p₁0, stays₁, out₁, long₁, j, le₁, lt₁, same₁, -, pz, -, m1, c1, a1, time₁⟩, -, u, q₂, p₂, y₂, q₂0, p₂0, stays₂, out₂, long₂, i, le₂, lt₂, same₂, -, pz', -, m2, c2, a2, time₂⟩ := l
  have j0 : (0 : ℝ) ≤ j * τ := by positivity
  have i0 : (0 : ℝ) ≤ i * τ := by positivity
  have w := whole (m := 0) sV (content_smooth contDiff_const) proper_smooth (rest_tame v0 low rate) v0 few rule (j0.trans le₁) (i0.trans le₂) y₁ q₁0 p₁0 stays₁ out₁ y₂ q₂0 (by rw [p₂0, neg_one_smul]) stays₂ out₂
  have e₁ := first_back (q := q j) (p := p j) (M := M j) (c := c j) (A := A j) (K := K) (R := R) (Ψ := Ψ) (by rw [same₁ 0 ⟨le_rfl, j0⟩, q₁0]) pz m1 c1 a1
  have e₂ := first_back (q := q' i) (p := p' i) (M := M' i) (c := c' i) (A := A' i) (K := K) (R := R) (Ψ := Ψ) (by rw [same₂ 0 ⟨le_rfl, i0⟩, q₂0]) pz' m2 c2 a2
  have e := e₁.trans e₂.symm
  simp only [neg_one_smul] at time₂
  have at0 : glue (answer K R (q j) (p j) (M j) (c j) (A j) Ψ z) (answer K R (q' i) (p' i) (M' i) (c' i) (A' i) Ψ z) 0 = begun K R M₀ Ψ z.1 z.2 [] := by rw [glue_after _ _ le_rfl, e₁]
  refine ⟨glue (answer K R (q j) (p j) (M j) (c j) (A j) Ψ z) (answer K R (q' i) (p' i) (M' i) (c' i) (A' i) Ψ z), hand Y m ω 0 (begun K R M₀ Ψ z.1 z.2 []), glue q₁ q₂, i, j,
    ⟨rule, u, t, _, w, long₂, long₁, le₂, lt₂, le₁, lt₁, fun s hs => by rw [glue_after _ _ hs.1, same₁ s hs], fun s hs => by rw [glue_before (by rw [q₁0, q₂0]) hs.1, same₂ s hs]⟩,
    fun s hs => glue_after _ _ hs.1, fun s hs => glue_before e hs.1, by rw [at0]; rfl, by rw [at0]; exact f, fun s hs => ?_⟩
  have h := two_halves m0 ω0 self time₁ time₂ e (by rw [e₁]; exact f) hs
  rw [e₁] at h
  rw [at0]
  exact h

/-- **A clock that is set at one size of space tells the time after and before, along whole histories.** The universe, its state and the clock are those of `Clockset.clock_tells`: at the size `a₀` the clock is set to the mark zero, beside any smooth rest.

Take `d` small enough for `ε` and `ζ`, and then `K` large enough. Exactly one state has this start. Ask it at starts with sizes within `d` of `a₀`. Finitely many good starts `G` carry a fixed part of what the state says there, and any finitely many starts there that are not good in both directions have together at most the part `ε` of the weight of `G`. Through each start `x` in `G` there is one history of the universe that goes from one end of the range of sizes to the other (`Across`). The moment zero is the one of the start, where the size is within `d` of `a₀`. What the state says along this history is `x₀ x s`, for all moments `s` from less than one step `τ` after the beginning to less than one step before the end. At each of these moments, before zero and after it, and for each mark `b`:
1. the rest under the condition that the clock shows `b` is `shown m ω (b - s)` times the rest `y₀ x` moved by its own energy for the time `s`, up to `η + ζ`;
2. so the clock shows the mark `b = s`, up to `η + 2 ζ`: how long after the size `a₀` it is, and for negative `s` how long before;
3. and it shows another mark `b` at most as strongly as `‖shown m ω (b - s)‖ + η + ζ`.
The time is the one of clocks at rest. -/
theorem clock_both {m : ℕ} (m0 : m ≠ 0) {ω : ℝ} (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) U) (sQ : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) Q) {Λ D L k : ℝ} (U0 : ∀ f, Λ ≤ U f) (Q0 : ∀ f, 0 ≤ Q f) (D0 : 0 ≤ D) (L0 : 0 ≤ L) (Λ0 : 0 < Λ)
    {α α₁ α₂ β₂ β₁ β a₀ R₀ r : ℝ} (bend : k < Real.exp (2 * α) * Λ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (h₀ : a₀ ∈ Ioo α₂ β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1)
    {S : (Fin n → ℝ) → ℝ} {y y₁ : (Fin n → ℝ) → Y} (sS : ContDiff ℝ (2 * n + 2 : ℕ) S) (sy : ContDiff ℝ (2 * n + 2 : ℕ) y) (sy₁ : ContDiff ℝ (2 * n + 2 : ℕ) y₁) (some : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (y f ≠ 0 ∨ y₁ f ≠ 0))
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε ζ : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < Real.exp (4 * α) * (Real.exp (2 * α) * Λ - k) → 0 < ε → 0 < ζ → ∃ d₀, 0 < d₀ ∧ ∀ d, 0 < d → d ≤ d₀ → ∃ t₀, 0 < t₀ ∧ ∀ τ, 0 < τ → ∃ q p M c A q' p' M' c' A', ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K →
      ∃ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => joint m g ω) Ψ Ψ₁ Ψ₂ ∧
        (∀ f, Ψ (join a₀ f) = Complex.exp (Complex.I * (K * S f : ℝ)) • set m (y f) ∧ Ψ₁ 0 (join a₀ f) = (Complex.I * K) • Complex.exp (Complex.I * (K * S f : ℝ)) • set m (y₁ f)) ∧
        (∀ Ψ' Ψ₁' Ψ₂', Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => joint m g ω) Ψ' Ψ₁' Ψ₂' → (∀ f, Ψ' (join a₀ f) = Ψ (join a₀ f) ∧ Ψ₁' 0 (join a₀ f) = Ψ₁ 0 (join a₀ f)) → Ψ' = Ψ) ∧
        0 < ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ∧
        ∀ s₀ k₀ : Fin (n + 1) → ℝ, ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1)) ∧ c₀ / (1 + ε) * ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
          (∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1) ∧ ¬(Bothways (ours U Q D L k) (fun _ => joint m g ω) α₁ β₁ t₀ M₀ δ τ R η q p M c A q' p' M' c' A' K Ψ (start K R s₀ k₀ x) ∧ Fresh m ω ζ (begun K R M₀ Ψ (spot K s₀ x.1) (push K R k₀ x.2) []))) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x)) ∧
          ∃ (x₀ : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℝ → Both m Y) (y₀ : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → Y) (Q₀ : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℝ → Fin (n + 1) → ℝ) (i j : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℕ), ∀ x ∈ G,
            Across (ours U Q D L k) (joint m g ω) α₁ β₁ t₀ τ δ q q' (start K R s₀ k₀ x) (i x) (j x) (Q₀ x) ∧
            (∀ s ∈ Icc 0 (j x * τ), x₀ x s = answer K R (q (j x)) (p (j x)) (M (j x)) (c (j x)) (A (j x)) Ψ (start K R s₀ k₀ x) s) ∧ (∀ s ∈ Icc 0 (i x * τ), x₀ x (-s) = answer K R (q' (i x)) (p' (i x)) (M' (i x)) (c' (i x)) (A' (i x)) Ψ (start K R s₀ k₀ x) s) ∧
            ‖x₀ x 0‖ ^ 2 = heft K R M₀ Ψ (start K R s₀ k₀ x) ∧ ‖x₀ x 0 - set m (y₀ x)‖ ≤ ζ * ‖x₀ x 0‖ ∧
            ∀ s ∈ Icc (-(i x * τ)) (j x * τ), (1 - η - 2 * ζ) * ‖x₀ x 0‖ ≤ ‖hand Y m ω s (x₀ x s)‖ ∧
              ∀ b, ‖hand Y m ω b (x₀ x s) - shown m ω (b - s) • (own g self).go s (y₀ x)‖ ≤ (η + ζ) * ‖x₀ x 0‖ ∧ ‖hand Y m ω b (x₀ x s)‖ ≤ (‖shown m ω (b - s)‖ + η + ζ) * ‖x₀ x 0‖ := by
  have mp := Nat.pos_of_ne_zero m0
  have ss : ∀ {u : (Fin n → ℝ) → Y}, ContDiff ℝ (2 * n + 2 : ℕ) u → ContDiff ℝ (2 * n + 2 : ℕ) fun f => set m (u f) := fun h => ((ContinuousLinearMap.restrictScalarsL ℂ Y (Both m Y) ℝ ℝ) (set m)).contDiff.comp h
  have ne : ∀ {u : Y}, u ≠ 0 → set m u ≠ 0 := fun {u} h z => h (norm_eq_zero.mp (by rw [← set_norm mp u, z, norm_zero]))
  have some' : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (set m (y f) ≠ 0 ∨ set m (y₁ f) ≠ 0) := some.imp fun f h => ⟨h.1, h.2.imp ne ne⟩
  have two : ((2 : ℕ) : WithTop ℕ∞) ≤ ((2 * n + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_add_left 2 (2 * n)
  have one : ((1 : ℕ) : WithTop ℕ∞) ≤ ((2 * n + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 2)
  obtain ⟨P, Θ, good⟩ := bounded_start (R₀ := R₀) (sS.of_le two) ((ss sy).of_le two) ((ss sy₁).of_le one) some' (R₀ + 2 * (β - α) + 3 + √n * (R₀ + 2 * (β - α) + 7))
  obtain ⟨v0, low, rate⟩ := ours_positive (β := β) (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) U0 Q0 D0 L0 Λ0 bend
  obtain ⟨R, c₀, R0', c0, H⟩ := near_both (Both m Y) (ours_smooth sU sQ D L k) (h := fun _ => joint m g ω) contDiff_const (fun _ => both_self self m ω) v0 low rate P Θ a₁ a₂ h₀ b₂ b₁ R0 hr le_rfl even₀ wide
  refine ⟨R, c₀, R0', c0, fun δ ε ζ δ0 few ε0 ζ0 => ?_⟩
  obtain ⟨d₀, d0', H⟩ := H δ ε (ζ / 2) δ0 few ε0 (by positivity)
  refine ⟨d₀, d0', fun d d0 hd => ?_⟩
  obtain ⟨t₀, t0, H⟩ := H d d0 hd
  refine ⟨t₀, t0, fun τ τ0 => ?_⟩
  obtain ⟨q, p, M, c, A, q', p', M', c', A', H⟩ := H τ τ0
  refine ⟨q, p, M, c, A, q', p', M', c', A', fun η η0 => ?_⟩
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
  have v0' := v0
  have each : ∀ x, ∃ (X : ℝ → Both m Y) (y₀ : Y) (Q₀ : ℝ → Fin (n + 1) → ℝ) (i j : ℕ), x ∈ G → Reads (ours U Q D L k) g self m ω α₁ β₁ t₀ M₀ δ τ R η ζ q p M c A q' p' M' c' A' K Ψ (start K R s₀ k₀ x) X y₀ Q₀ i j := fun x => by
    by_cases hx : x ∈ G
    · obtain ⟨X, y₀, Q₀, i, j, r⟩ := reads m0 ω0 self (ours_smooth (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) D L k) v0' (fun q hq => low q ⟨a₁.le.trans hq.1, hq.2.trans b₁.le⟩) (fun q hq => rate q ⟨a₁.le.trans hq.1, hq.2.trans b₁.le⟩) few τ0.le (hG x hx).2.1 (fresh _ (hG x hx).2.2)
      exact ⟨X, y₀, Q₀, i, j, fun _ => r⟩
    · exact ⟨0, 0, 0, 0, 0, fun h => absurd h hx⟩
  choose X y₀ Q₀ i j r using each
  exact ⟨X, y₀, Q₀, i, j, fun x hx => r x hx⟩

end cosmos

#print axioms three_kinds
#print axioms small_share
#print axioms near_both
#print axioms rest_tame
#print axioms across_size
#print axioms across_time
#print axioms two_halves
#print axioms first_back
#print axioms reads
#print axioms clock_both
end Clockbothways
