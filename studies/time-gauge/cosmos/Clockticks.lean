import Nearclock
import Zeromark
import Samemark

/- **One time for nearly all of the state near one size, with as many steps as one wants.**

A universe has one size and `n` fields. Its state obeys the equation without time and nothing else. At the size `a₀` of space a start is given in which a clock stands at the mark zero beside any other matter. This file joins three results: the clock shows the time before and after along whole histories (`Nearclock.clock_both`), the mark zero is the size `a₀` (`Zeromark.zero_mark`), and a clock with enough levels gives all histories one time together (`Samemark`).

**What is proved.** `ticks`. Take a start at the size `a₀`. There is a time `t₀ > 0`, which depends on the start, the range, `δ` and `ε`, and not on any clock. As it is proved here, it gets smaller if `ε` does. Take any number `N` of steps, any length `σ` of a step with `N σ ≤ t₀`, and any error `e`. Then there is a clock for which the following is right, whatever the energy of the other matter is, if the slab around `a₀` is thin enough and `K` is large enough. Exactly one state has this start. Nearly all of what it says in the slab, for fields up to a bound, comes from starts through which a whole history of the universe goes, on which the clock shows at each moment how long ago space had the size `a₀`, or how long it still takes until then (`Tells`). Each history lasts at least `N` steps before and after its moment zero, and at this moment space has the size `a₀` up to the part `e` of one step. Now ask about the other matter under the condition that the clock shows the mark `i₀ σ`, for a whole number `i₀` between `-N` and `N`. Add up the answers of all these histories at the moments `i σ` with `|i| < N`, without saying which of them is meant. Moments further away from the size `a₀` are not asked. The result is that of the matter at the start, moved on by its own energy for the time `i₀ σ`. This is true for each history alone and for any of them together. The question names no history, and the time is negative before the size `a₀`. At each of these marks the question that always gets the answer yes has nearly the weight of all these starts, so the sums are not small. So in this part of the state there is one time, the clock shows it, and it has as many steps as one wants.
All errors are at most `e`. `not_twice` says why the slab has to be chosen after the clock: a clock that is set at one moment of a history is not set at another moment which it tells apart from the first.

**What this does not show.** The clock is set by hand and is ideal: its levels have equal distances, and it does not act on the other matter. Its steps are fixed before `K`, and `K₀` and the thickness of the slab depend on the clock, on the rest and on `e`. So nothing is said about one fixed `K` and ever finer clocks. All steps together last at most `t₀`: more steps are shorter steps. Nothing is said about starts with a size far from `a₀`. The weight of the good starts is at least a fixed part `c₀ / (1 + ε)` of what the state says in the slab, and all other starts have at most the part `ε` of the weight of the good ones. That is the sense of "nearly all". The packets with which the state is asked are put in by us. There is one size, and the number of fields is finite. Between the marks `i₀ σ` the sums say nothing, but `Tells` does, for each history alone. -/
namespace Clockticks
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Anypart Manystarts Manytones Mostof Mostgood Everyfield Fieldlocal Fieldhistories Allthrough Likeours Fieldexists Anystart Clockbeside Clockinside Nearsize Nearstarts Clockset Fieldway Backwards Anydirection Clockback Wholehistory Clockbothways Zeromark
open Samemark (Sharp enough)
open Fieldenergy (join)

universe u
variable {n : ℕ} {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] {m : ℕ} {ω : ℝ} {g : Y →L[ℂ] Y}

/-! ### One history -/

/-- **The question at the mark `b`, with no moment, before and after.** `x` is what the state says along a history. The rest is asked with `B` at the mark `b` at the moments `i σ` of the history, for all whole numbers `i` between `-N` and `N`, and the answers are added up. -/
noncomputable def all_asked {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (L : ℝ → W →L[ℂ] Y) (B : Y →L[ℂ] Y) (x : ℝ → W) (σ : ℝ) (N : ℕ) (b : ℝ) : ℝ := ∑ i ∈ Finset.Ioo (-(N : ℤ)) N, (⟪L b (x (i * σ)), B (L b (x (i * σ)))⟫_ℂ).re

/-- Two different marks between `-N σ` and `N σ` are told apart by a clock that is sharp up to `2 N σ`. -/
theorem told_apart {σ ε : ℝ} (σ0 : 0 < σ) {N : ℕ} (sharp : Sharp m ω σ ε (2 * N)) {i i₀ : ℤ} (hi : i ∈ Finset.Ioo (-(N : ℤ)) N) (h₀ : i₀ ∈ Finset.Ioo (-(N : ℤ)) N) (ne : i ≠ i₀) : ‖shown m ω (i₀ * σ - i * σ)‖ ≤ ε := by
  rw [Finset.mem_Ioo] at hi h₀
  have a : (1 : ℝ) ≤ |(i₀ : ℝ) - i| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr ne.symm)
  have b : |(i₀ : ℝ) - i| ≤ 2 * N := by
    have : |i₀ - i| ≤ 2 * (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    exact_mod_cast this
  have e : |(i₀ : ℝ) * σ - i * σ| = |(i₀ : ℝ) - i| * σ := by rw [← sub_mul, abs_mul, abs_of_pos σ0]
  refine sharp _ ?_ ?_ <;> rw [e]
  · exact le_mul_of_one_le_left σ0.le a
  · push_cast
    exact mul_le_mul_of_nonneg_right b σ0.le

/-- **One history, at the mark `i₀ σ`, before or after.** The answers at all moments together are the answer of the rest `y₀` at the start, moved by its own energy for the time `i₀ σ`. -/
theorem one_time (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {σ ε κ : ℝ} (σ0 : 0 < σ) {N : ℕ} (sharp : Sharp m ω σ ε (2 * N)) (m0 : 0 < m) {X : ℝ → Both m Y} {y₀ : Y} (size : ‖y₀‖ ≤ 2 * ‖X 0‖)
    (h : ∀ i ∈ Finset.Ioo (-(N : ℤ)) N, ∀ b, ‖hand Y m ω b (X (i * σ)) - shown m ω (b - i * σ) • (own g self).go (i * σ) y₀‖ ≤ κ * ‖X 0‖ ∧ ‖hand Y m ω b (X (i * σ))‖ ≤ (‖shown m ω (b - i * σ)‖ + κ) * ‖X 0‖)
    {i₀ : ℤ} (h₀ : i₀ ∈ Finset.Ioo (-(N : ℤ)) N) {B : Y →L[ℂ] Y} (B1 : ‖B‖ ≤ 1) :
    |all_asked (hand Y m ω) B X σ N (i₀ * σ) - (⟪(own g self).go (i₀ * σ) y₀, B ((own g self).go (i₀ * σ) y₀)⟫_ℂ).re| ≤ (κ * κ + 4 * κ + 2 * N * (ε + κ) ^ 2) * ‖X 0‖ ^ 2 := by
  have right := (h i₀ h₀ (i₀ * σ)).1
  rw [sub_self, shown_zero m0, one_smul] at right
  have near := near_square B1 right ((LinearIsometry.norm_map _ _).trans_le size)
  have card : (((Finset.Ioo (-(N : ℤ)) N).erase i₀).card : ℝ) ≤ 2 * N := by
    have a : ((Finset.Ioo (-(N : ℤ)) N).erase i₀).card ≤ 2 * N := (Finset.card_erase_le).trans (by rw [Int.card_Ioo]; omega)
    exact_mod_cast a
  have rest : |∑ i ∈ (Finset.Ioo (-(N : ℤ)) N).erase i₀, (⟪hand Y m ω (i₀ * σ) (X (i * σ)), B (hand Y m ω (i₀ * σ) (X (i * σ)))⟫_ℂ).re| ≤ 2 * N * (((ε + κ) * ‖X 0‖) ^ 2) := by
    calc _ ≤ ∑ i ∈ (Finset.Ioo (-(N : ℤ)) N).erase i₀, |(⟪hand Y m ω (i₀ * σ) (X (i * σ)), B (hand Y m ω (i₀ * σ) (X (i * σ)))⟫_ℂ).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ (Finset.Ioo (-(N : ℤ)) N).erase i₀, ((ε + κ) * ‖X 0‖) ^ 2 := Finset.sum_le_sum fun i hi => by
        have k := Finset.mem_erase.mp hi
        refine (at_most B1 _).trans (pow_le_pow_left₀ (norm_nonneg _) ((h i k.2 _).2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) 2)
        linarith [told_apart σ0 sharp k.2 h₀ k.1]
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right card (sq_nonneg _)
  rw [all_asked, ← Finset.add_sum_erase _ _ h₀, add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add near rest).trans (le_of_eq ?_))
  ring

omit [CompleteSpace Y] in
/-- **The clock shows the mark.** The weight at the mark `i₀ σ` at all moments together is at least the weight at the moment `i₀ σ`. -/
theorem one_shown {σ k : ℝ} {N : ℕ} {X : ℝ → Both m Y} (k0 : 0 ≤ k) {i₀ : ℤ} (h₀ : i₀ ∈ Finset.Ioo (-(N : ℤ)) N) (now : k * ‖X 0‖ ≤ ‖hand Y m ω (i₀ * σ) (X (i₀ * σ))‖) : k ^ 2 * ‖X 0‖ ^ 2 ≤ all_asked (hand Y m ω) (ContinuousLinearMap.id ℂ Y) X σ N (i₀ * σ) := by
  have sq : ∀ v : Y, (⟪v, (ContinuousLinearMap.id ℂ Y) v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => by
    rw [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [← mul_pow, all_asked]
  simp only [sq]
  exact (pow_le_pow_left₀ (mul_nonneg k0 (norm_nonneg _)) now 2).trans (Finset.single_le_sum (f := fun i : ℤ => ‖hand Y m ω (i₀ * σ) (X (i * σ))‖ ^ 2) (fun i _ => sq_nonneg _) h₀)

omit [CompleteSpace Y] in
/-- **A clock is not set twice.** `w` is what the state says at the moment `s` of a history on which the clock was set at the moment zero, and `a` is the size of what it says at the moment zero. If the clock is also set to zero at the moment `s`, up to `ζ`, then it hardly tells the moment `s` from the moment zero: `‖shown m ω (0 - s)‖` is near one. So for a clock that tells them apart, a start that lies at the moment `s` of this history is not a start with a clock that is set. This is why the slab around the size `a₀` has to be chosen after the clock. -/
theorem not_twice (m0 : 0 < m) {η ζ s a : ℝ} (η0 : 0 ≤ η) (ζ0 : 0 ≤ ζ) (ζ1 : ζ ≤ 1) (a0 : 0 < a) {w : Both m Y} (one : ‖hand Y m ω s w‖ ≤ ‖w‖) (now : (1 - η - 2 * ζ) * a ≤ ‖hand Y m ω s w‖) (other : ‖hand Y m ω 0 w‖ ≤ (‖shown m ω (0 - s)‖ + η + ζ) * a) (again : Fresh m ω ζ w) : 1 - 2 * η - 4 * ζ ≤ ‖shown m ω (0 - s)‖ := by
  have b := norm_sub_norm_le w (set m (hand Y m ω 0 w))
  rw [set_norm m0] at b
  have c : ‖w - set m (hand Y m ω 0 w)‖ ≤ ζ * ‖w‖ := again
  have d := mul_le_mul_of_nonneg_left (now.trans one) (by linarith : 0 ≤ 1 - ζ)
  refine le_of_mul_le_mul_right ?_ a0
  nlinarith [mul_nonneg (mul_nonneg ζ0 η0) a0.le, mul_nonneg (mul_nonneg ζ0 ζ0) a0.le]

/-! ### The small numbers -/

/-- One small number for all errors. -/
theorem small_error {κ e : ℝ} {N : ℕ} (N0 : 0 < N) (κ0 : 0 < κ) (κ1 : κ ≤ 1 / 4) (hκ : 14 * N * κ ≤ e) : (κ + κ) * (κ + κ) + 4 * (κ + κ) + 2 * N * (κ + (κ + κ)) ^ 2 ≤ e ∧ 6 * κ ≤ e := by
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast N0
  have a := mul_le_mul_of_nonneg_right N1 κ0.le
  have b := mul_le_mul_of_nonneg_left κ1 κ0.le
  have c := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ N)
  constructor <;> nlinarith

/-- A history that lasts `N` steps of the clock is followed for at least `N - 1` of them, if the steps `τ` by which it is followed are not longer. -/
theorem long_enough {N k : ℕ} {σ τ t₀ t : ℝ} (hN : N * σ ≤ t₀) (hτ : τ ≤ σ) (l : t₀ ≤ t) (b : t < (k + 1) * τ) : ((N : ℝ) - 1) * σ ≤ k * τ := by linarith

/-- A size in the slab is within `d` of `a₀`. -/
theorem within {x a d : ℝ} (h : x ∈ Icc (a - d) (a + d)) : |x - a| ≤ d := abs_sub_le_iff.mpr ⟨by linarith [h.2], by linarith [h.1]⟩

/-- The moments `i σ` with `|i| < N` lie in the history. -/
theorem inside {N : ℕ} {σ a b : ℝ} (σ0 : 0 < σ) (ha : ((N : ℝ) - 1) * σ ≤ a) (hb : ((N : ℝ) - 1) * σ ≤ b) {i : ℤ} (hi : i ∈ Finset.Ioo (-(N : ℤ)) N) : (i : ℝ) * σ ∈ Icc (-a) b := by
  rw [Finset.mem_Ioo] at hi
  have h₁ : -((N : ℝ) - 1) ≤ i := by have : -((N : ℤ) - 1) ≤ i := by omega
                                     exact_mod_cast this
  have h₂ : (i : ℝ) ≤ (N : ℝ) - 1 := by have : i ≤ (N : ℤ) - 1 := by omega
                                        exact_mod_cast this
  have := mul_le_mul_of_nonneg_right h₁ σ0.le
  have := mul_le_mul_of_nonneg_right h₂ σ0.le
  constructor <;> linarith

/-! ### A start that tells the time -/

/-- **The start `z` tells the time**, up to the error `e`, with `N` steps of the length `σ`. `Q₀` is a whole history of the universe through `z`, which goes from one end of the range of sizes to the other and lasts at least the time `t₀` before and after the moment zero (`Across`). `X s` is what the state says at the moment `s` of this history, and `y₀` is the rest at the start.
1. The state is followed for at least `N - 1` steps of the clock before and after the moment zero.
2. At the moment zero the clock is set to zero, beside `y₀`.
3. At each moment `s` the clock shows the mark `s`, and under the condition that it shows `b` the rest is `shown m ω (b - s)` times `y₀` moved by its own energy for the time `s`. Another mark `b` is shown at most as strongly as `‖shown m ω (b - s)‖ + e`.
4. Space has the size `a₀` at exactly one moment of the history, and this moment is at most the part `e` of one step away from zero. -/
def Tells (V : (Fin (n + 1) → ℝ) → ℝ) (g : Y →L[ℂ] Y) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (m : ℕ) (ω α₁ β₁ a₀ t₀ : ℝ) (M₀ : Fin (n + 1) → Fin (n + 1) → ℂ) (δ τ R e σ : ℝ) (N : ℕ) (q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ) (M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ) (c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ) (A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ)
    (q' p' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ) (M' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ) (c' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ) (A' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ) (K : ℝ) (Ψ : (Fin (n + 1) → ℝ) → Both m Y) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) (X : ℝ → Both m Y) (y₀ : Y) (Q₀ : ℝ → Fin (n + 1) → ℝ) (i j : ℕ) : Prop :=
  Across V (joint m g ω) α₁ β₁ t₀ τ δ q q' z i j Q₀ ∧ ((N : ℝ) - 1) * σ ≤ i * τ ∧ ((N : ℝ) - 1) * σ ≤ j * τ ∧
  (∀ s ∈ Icc 0 (j * τ), X s = answer K R (q j) (p j) (M j) (c j) (A j) Ψ z s) ∧ (∀ s ∈ Icc 0 (i * τ), X (-s) = answer K R (q' i) (p' i) (M' i) (c' i) (A' i) Ψ z s) ∧
  ‖X 0‖ ^ 2 = heft K R M₀ Ψ z ∧ ‖X 0 - set m y₀‖ ≤ e * ‖X 0‖ ∧
  (∀ s ∈ Icc (-(i * τ)) (j * τ), (1 - e) * ‖X 0‖ ≤ ‖hand Y m ω s (X s)‖ ∧
    ∀ b, ‖hand Y m ω b (X s) - shown m ω (b - s) • (own g self).go s y₀‖ ≤ e * ‖X 0‖ ∧ ‖hand Y m ω b (X s)‖ ≤ (‖shown m ω (b - s)‖ + e) * ‖X 0‖) ∧
  ∃ u t P₀, Crosses V (content fun _ => joint m g ω) proper α₁ β₁ u t z Q₀ P₀ ∧ i * τ ≤ u ∧ j * τ ≤ t ∧ ∃ s₀ ∈ Icc (-u) t, |s₀| ≤ e * σ ∧ Q₀ s₀ 0 = a₀ ∧ ∀ s ∈ Icc (-u) t, Q₀ s 0 = a₀ → s = s₀

/-- What `Clockbothways.Reads` says with one small number `κ` is that the start tells the time. -/
theorem tells (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {V : (Fin (n + 1) → ℝ) → ℝ} (sV : ContDiff ℝ (0 + 3 : ℕ) V) {α₁ β₁ a₀ t₀ v C₁ δ τ R κ e σ d : ℝ} {N : ℕ} (v0 : 0 < v) (low : ∀ q, q 0 ∈ Icc α₁ β₁ → v ≤ V q) (rate : ∀ q, q 0 ∈ Icc α₁ β₁ → |hill V q 0| ≤ C₁ * V q) (few : Real.exp (3 * (β₁ - α₁)) * δ < v) (h₀ : a₀ ∈ Icc α₁ β₁) (κ0 : 0 < κ) (hκ : 6 * κ ≤ e) (hN : N * σ ≤ t₀) (hτ : τ ≤ σ) (hd : d / slowest α₁ β₁ v δ ≤ e * σ)
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} {q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ} {c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ} {A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ}
    {q' p' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {M' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ} {c' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ} {A' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ} {K : ℝ} {Ψ : (Fin (n + 1) → ℝ) → Both m Y} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} {X : ℝ → Both m Y} {y₀ : Y} {Q₀ : ℝ → Fin (n + 1) → ℝ} {i j : ℕ}
    (near : |z.1 0 - a₀| ≤ d) (r : Reads V g self m ω α₁ β₁ t₀ M₀ δ τ R κ κ q p M c A q' p' M' c' A' K Ψ z X y₀ Q₀ i j) : Tells V g self m ω α₁ β₁ a₀ t₀ M₀ δ τ R e σ N q p M c A q' p' M' c' A' K Ψ z X y₀ Q₀ i j := by
  obtain ⟨a, x₁, x₂, w, f, r⟩ := r
  have l : ((N : ℝ) - 1) * σ ≤ i * τ ∧ ((N : ℝ) - 1) * σ ≤ j * τ := by
    obtain ⟨-, u, t, P₀, -, tu, tt, -, hu, -, ht, -⟩ := a
    exact ⟨long_enough hN hτ tu hu, long_enough hN hτ tt ht⟩
  have up : ∀ {x y : ℝ}, x ≤ y → x * ‖X 0‖ ≤ y * ‖X 0‖ := fun h => mul_le_mul_of_nonneg_right h (norm_nonneg _)
  refine ⟨a, l.1, l.2, x₁, x₂, w, f.trans (up (by linarith)), fun s hs => ⟨(up (by linarith)).trans (r s hs).1, fun b => ⟨((r s hs).2 b).1.trans (up (by linarith)), ((r s hs).2 b).2.trans (up (by linarith))⟩⟩, ?_⟩
  obtain ⟨u, t, P₀, y, hu, ht, s₀, hs₀, e₀, le, one⟩ := zero_mark sV v0 low rate few a h₀ near
  exact ⟨u, t, P₀, y, hu, ht, s₀, hs₀, le.trans hd, e₀, fun s hs => (one s hs).1⟩

/-- **One start at the mark `i₀ σ`**: what the answers at all moments together are, and that the clock shows this mark with nearly the whole weight. -/
theorem one_start (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (m0 : 0 < m) {V : (Fin (n + 1) → ℝ) → ℝ} {α₁ β₁ t₀ δ τ R κ e σ : ℝ} {N : ℕ} (N0 : 0 < N) (σ0 : 0 < σ) (κ0 : 0 < κ) (κ1 : κ ≤ 1 / 4) (hκ : 14 * N * κ ≤ e) (hN : N * σ ≤ t₀) (hτ : τ ≤ σ) (sharp : Sharp m ω σ κ (2 * N))
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} {q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ} {c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ} {A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ}
    {q' p' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {M' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ} {c' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ} {A' : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ} {K : ℝ} {Ψ : (Fin (n + 1) → ℝ) → Both m Y} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} {X : ℝ → Both m Y} {y₀ : Y} {Q₀ : ℝ → Fin (n + 1) → ℝ} {i j : ℕ}
    (r : Reads V g self m ω α₁ β₁ t₀ M₀ δ τ R κ κ q p M c A q' p' M' c' A' K Ψ z X y₀ Q₀ i j) {i₀ : ℤ} (h₀ : i₀ ∈ Finset.Ioo (-(N : ℤ)) N) :
    (1 - e) * heft K R M₀ Ψ z ≤ all_asked (hand Y m ω) (ContinuousLinearMap.id ℂ Y) X σ N (i₀ * σ) ∧
      ∀ B : Y →L[ℂ] Y, ‖B‖ ≤ 1 → |all_asked (hand Y m ω) B X σ N (i₀ * σ) - (⟪(own g self).go (i₀ * σ) y₀, B ((own g self).go (i₀ * σ) y₀)⟫_ℂ).re| ≤ e * heft K R M₀ Ψ z := by
  obtain ⟨a, -, -, w, f, r⟩ := r
  obtain ⟨-, u, t, P₀, -, tu, tt, -, hu, -, ht, -⟩ := a
  have mem := fun (i : ℤ) hi => inside (i := i) σ0 (long_enough hN hτ tu hu) (long_enough hN hτ tt ht) hi
  obtain ⟨s₁, s₂⟩ := small_error N0 κ0 κ1 hκ
  have size : ‖y₀‖ ≤ 2 * ‖X 0‖ := by
    have := norm_sub_norm_le (set m y₀) (X 0)
    rw [set_norm m0, norm_sub_rev] at this
    nlinarith [norm_nonneg (X 0)]
  rw [← w]
  refine ⟨?_, fun B B1 => ?_⟩
  · refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans (one_shown (k := 1 - κ - 2 * κ) (by linarith) h₀ (r _ (mem i₀ h₀)).1)
    nlinarith [sq_nonneg κ]
  · refine (one_time self σ0 sharp m0 (κ := κ + κ) size (fun i hi b => ⟨((r _ (mem i hi)).2 b).1, ?_⟩) h₀ B1).trans (mul_le_mul_of_nonneg_right s₁ (sq_nonneg _))
    have := ((r _ (mem i hi)).2 b).2
    rwa [add_assoc] at this

/-- **One time for nearly all of the state near the size `a₀`, with as many steps as one wants.** The universe has one size and `n` fields with any smooth energy, as in `Likeours`, and its state obeys the equation without time. The start at the size `a₀` is given by `S`, `y` and `y₁`. Beside the rest stands a clock with `m` levels that is set to zero.

First comes the time `t₀ > 0`, for the start and for `δ` and `ε`. Then take any number `N` of steps, any length `σ` with `N σ ≤ t₀`, and any error `e`. There is a rate `ω` so that every clock with at least `m₁` levels does the following, for every energy `g` of the rest, every slab of a thickness `d ≤ d₀`, every `τ ≤ σ` and every `K ≥ K₀`. Exactly one state has this start. Ask it at starts with sizes within `d` of `a₀`.
1. Finitely many starts `G` carry a fixed part of what the state says there, and each of them tells the time (`Tells`): through it goes a whole history that lasts at least `N` steps before and after the moment zero, at each moment `s` of it the clock shows `s`, and space has the size `a₀` at the moment zero, up to the part `e` of a step.
2. Any finitely many starts there that do not tell the time have together at most the part `ε` of the weight of `G`.
3. Take any of the starts in `G` together, and a mark `i₀ σ` with a whole number `i₀` between `-N` and `N`. The clock shows this mark with at least the part `1 - e` of the weight. Ask the rest with any `B` at this mark, and add up the answers of all histories at all moments `i σ`. The sum is what the rests at the starts answer, each moved by its own energy for the time `i₀ σ`, up to the part `e` of the weight. This time is the same for all histories. -/
theorem ticks {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) U) (sQ : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) Q) {Λ D L k : ℝ} (U0 : ∀ f, Λ ≤ U f) (Q0 : ∀ f, 0 ≤ Q f) (D0 : 0 ≤ D) (L0 : 0 ≤ L) (Λ0 : 0 < Λ)
    {α α₁ α₂ β₂ β₁ β a₀ R₀ r : ℝ} (bend : k < Real.exp (2 * α) * Λ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (h₀ : a₀ ∈ Ioo α₂ β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1)
    {S : (Fin n → ℝ) → ℝ} {y y₁ : (Fin n → ℝ) → Y} (sS : ContDiff ℝ (2 * n + 2 : ℕ) S) (sy : ContDiff ℝ (2 * n + 2 : ℕ) y) (sy₁ : ContDiff ℝ (2 * n + 2 : ℕ) y₁) (some : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (y f ≠ 0 ∨ y₁ f ≠ 0))
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < Real.exp (4 * α) * (Real.exp (2 * α) * Λ - k) → 0 < ε → ∃ t₀, 0 < t₀ ∧
      ∀ N : ℕ, 0 < N → ∀ σ : ℝ, 0 < σ → N * σ ≤ t₀ → ∀ e : ℝ, 0 < e → ∃ ω, 0 < ω ∧ ∃ m₁, 0 < m₁ ∧ ∀ m : ℕ, m₁ ≤ m →
      ∀ (g : Y →L[ℂ] Y) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ), ∃ d₀, 0 < d₀ ∧ ∀ d, 0 < d → d ≤ d₀ → ∀ τ, 0 < τ → τ ≤ σ → ∃ q p M c A q' p' M' c' A', ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K →
      ∃ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => joint m g ω) Ψ Ψ₁ Ψ₂ ∧
        (∀ f, Ψ (join a₀ f) = Complex.exp (Complex.I * (K * S f : ℝ)) • set m (y f) ∧ Ψ₁ 0 (join a₀ f) = (Complex.I * K) • Complex.exp (Complex.I * (K * S f : ℝ)) • set m (y₁ f)) ∧
        (∀ Ψ' Ψ₁' Ψ₂', Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => joint m g ω) Ψ' Ψ₁' Ψ₂' → (∀ f, Ψ' (join a₀ f) = Ψ (join a₀ f) ∧ Ψ₁' 0 (join a₀ f) = Ψ₁ 0 (join a₀ f)) → Ψ' = Ψ) ∧
        0 < ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ∧
        ∀ s₀ k₀ : Fin (n + 1) → ℝ, ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1)) ∧ c₀ / (1 + ε) * ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
          (∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1) ∧ ¬∃ X y₀ Q₀ i j, Tells (ours U Q D L k) g self m ω α₁ β₁ a₀ t₀ M₀ δ τ R e σ N q p M c A q' p' M' c' A' K Ψ (start K R s₀ k₀ x) X y₀ Q₀ i j) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x)) ∧
          ∃ (X : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℝ → Both m Y) (y₀ : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → Y) (Q₀ : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℝ → Fin (n + 1) → ℝ) (i j : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℕ),
            (∀ x ∈ G, Tells (ours U Q D L k) g self m ω α₁ β₁ a₀ t₀ M₀ δ τ R e σ N q p M c A q' p' M' c' A' K Ψ (start K R s₀ k₀ x) (X x) (y₀ x) (Q₀ x) (i x) (j x)) ∧
            ∀ F ⊆ G, ∀ i₀ ∈ Finset.Ioo (-(N : ℤ)) N,
              (1 - e) * ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ∑ x ∈ F, all_asked (hand Y m ω) (ContinuousLinearMap.id ℂ Y) (X x) σ N (i₀ * σ) ∧
              ∀ B : Y →L[ℂ] Y, ‖B‖ ≤ 1 → |∑ x ∈ F, all_asked (hand Y m ω) B (X x) σ N (i₀ * σ) - ∑ x ∈ F, (⟪(own g self).go (i₀ * σ) (y₀ x), B ((own g self).go (i₀ * σ) (y₀ x))⟫_ℂ).re| ≤ e * ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) := by
  obtain ⟨v0, low, rate⟩ := ours_positive (β := β) (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) U0 Q0 D0 L0 Λ0 bend
  have low' := fun (q : Fin (n + 1) → ℝ) (hq : q 0 ∈ Icc α₁ β₁) => low q ⟨a₁.le.trans hq.1, hq.2.trans b₁.le⟩
  have rate' := fun (q : Fin (n + 1) → ℝ) (hq : q 0 ∈ Icc α₁ β₁) => rate q ⟨a₁.le.trans hq.1, hq.2.trans b₁.le⟩
  have sV : ContDiff ℝ (0 + 3 : ℕ) (ours U Q D L k) := ours_smooth (sU.of_le (by norm_cast; omega)) (sQ.of_le (by norm_cast; omega)) D L k
  have hₐ : a₀ ∈ Icc α₁ β₁ := ⟨a₂.le.trans h₀.1.le, h₀.2.le.trans b₂.le⟩
  obtain ⟨R, c₀, R0', c0, H⟩ := Nearclock.clock_both sU sQ U0 Q0 D0 L0 Λ0 bend a₁ a₂ h₀ b₂ b₁ R0 hr sS sy sy₁ some even₀ wide
  refine ⟨R, c₀, R0', c0, fun δ ε δ0 few ε0 => ?_⟩
  obtain ⟨t₀, t0, H⟩ := H δ ε δ0 few ε0
  refine ⟨t₀, t0, fun N N0 σ σ0 hN e e0 => ?_⟩
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  obtain ⟨κ, κ0, κ1, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 14 * N * κ ≤ e := by
    refine ⟨min (1 / 4) (e / (14 * N)), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    have := min_le_right (1 / 4) (e / (14 * N))
    rwa [le_div_iff₀' (by positivity)] at this
  have hκ' := (small_error N0 κ0 κ1 hκ).2
  obtain ⟨ω, ω0, m₁, m10, sharp⟩ := enough σ0 κ0 (by omega : 0 < 2 * N)
  refine ⟨ω, ω0, m₁, m10, fun m hm g self => ?_⟩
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
  refine ⟨G, hG, sum, fun F hF => rest F fun x hx => ⟨(hF x hx).1, fun good => (hF x hx).2 ?_⟩, X, y₀, Q₀, i, j, fun x hx => tells self sV v0 low' rate' few hₐ κ0 hκ' hN hτ hd' (near x (hG x hx)) (said x hx), fun F hF i₀ hi₀ => ?_⟩
  · obtain ⟨X, y₀, Q₀, i, j, said⟩ := reads mp.ne' ω0.ne' self sV v0 low' rate' few τ0.le good.1 good.2
    exact ⟨X, y₀, Q₀, i, j, tells self sV v0 low' rate' few hₐ κ0 hκ' hN hτ hd' (near x (hF x hx).1) said⟩
  · have each := fun x hx => one_start self mp N0 σ0 κ0 κ1 hκ hN hτ (sharp m hm) (said x (hF hx)) hi₀
    refine ⟨?_, fun B B1 => ?_⟩
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x hx => (each x hx).1
    · rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => (each x hx).2 B B1)

#print axioms told_apart
#print axioms one_time
#print axioms one_shown
#print axioms not_twice
#print axioms small_error
#print axioms long_enough
#print axioms within
#print axioms inside
#print axioms tells
#print axioms one_start
#print axioms ticks
end Clockticks
