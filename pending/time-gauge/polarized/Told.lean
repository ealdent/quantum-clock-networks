import Standing

/- **Two heavy clocks and the ratio of what they show.** Two clocks rest at different distances from the axis, inside matter that bends the spacetime. The quantum theory has a state of the clocks and the waves in which practically nothing changes and in which the total energy is given. In this state the readings of the two clocks are tied to each other, and the factor between them is the ratio of their rates in the solution of Einstein's equations. For the matter of `Standing` this factor is an explicit function of the weight and falls strictly with it. So the clocks can tell from each other's readings how heavy they are, although nothing happens. -/
namespace Told
open Filter Topology MeasureTheory Set

/-! ### Two clocks in a state in which nothing changes -/
section quantum
open Dials
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {m K : ℕ}

theorem chance_sum (D : Set (Fin m → Fin K)) [DecidablePred (· ∈ D)] {Φ : PiLp 2 (fun _ : Fin m → Fin K => V)} (Φ1 : ‖Φ‖ = 1) : chance D Φ = ∑ d ∈ Finset.univ.filter (· ∈ D), ‖dial Φ d‖ ^ 2 := by
  classical
  rw [chance, Φ1, one_pow, div_one, out_sq]
  refine Finset.sum_congr (Finset.filter_congr fun d _ => ?_) fun _ _ => rfl
  simp

/-- The chance of one thing or another is at most the sum of the two chances. -/
theorem either (K0 : 0 < K) {A B C : Set (Fin m → Fin K)} (h : ∀ d ∈ A, d ∈ B → d ∈ C) {Φ : PiLp 2 (fun _ : Fin m → Fin K => V)} (Φ1 : ‖Φ‖ = 1) : chance A Φ ≤ chance C Φ + (1 - chance B Φ) := by
  classical
  have total : ∑ d, ‖dial Φ d‖ ^ 2 = 1 := by rw [← PiLp.norm_sq_eq_of_L2, dial_norm K0, Φ1, one_pow]
  rw [chance_sum A Φ1, chance_sum B Φ1, chance_sum C Φ1, ← total, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  have p := sq_nonneg ‖dial Φ d‖
  by_cases a : d ∈ A <;> by_cases b : d ∈ B <;> by_cases c : d ∈ C <;> simp only [a, b, c, if_true, if_false] <;> first | linarith | exact absurd (h d a b) c
/-- Two clocks that follow one moment at the rates `k * r` and `r` are tied to each other, and each of them shows any reading as good as any other. -/
theorem pair (K0 : 0 < K) {P r k η δ τ : ℝ} (r0 : 0 < r) (k0 : 0 < k) (k1 : k ≤ 1) (η0 : 0 < η) (δ0 : 0 < δ) {Φ : PiLp 2 (fun _ : Fin 2 → Fin K => V)} (Φ1 : ‖Φ‖ = 1) {moment : (Fin 2 → Fin K) → ℝ} {g : (Fin 2 → Fin K) → Fin 2 → ℝ} (h0 : ∀ d, g d 0 = moment d * (k * r)) (h1 : ∀ d, g d 1 = moment d * r)
    (tied : 1 - η / 2 ≤ chance {d | d ∈ Untimed.near K P (g d) δ} Φ) (free : ∀ t, chance {d | |moment d - t| ≤ (τ + δ) / r} Φ ≤ η / 2) :
    1 - η ≤ chance {d | |Untimed.reading K P (d 0) - k * Untimed.reading K P (d 1)| ≤ 2 * δ} Φ ∧ ∀ z, chance {d | |Untimed.reading K P (d 1) - z| ≤ τ} Φ ≤ η := by
  refine ⟨((sub_le_sub_left (half_le_self η0.le) 1).trans tied).trans (chance_mono _ _ (fun d hd => ?_) Φ), fun z => ?_⟩
  · have a := abs_le.mp (hd 0)
    have b := abs_le.mp (hd 1)
    rw [h0] at a
    rw [h1] at b
    show |Untimed.reading K P (d 0) - k * Untimed.reading K P (d 1)| ≤ 2 * δ
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left b.1 k0.le, mul_le_mul_of_nonneg_left b.2 k0.le, mul_le_mul_of_nonneg_right k1 δ0.le]
  · refine (either K0 (B := {d | d ∈ Untimed.near K P (g d) δ}) (C := {d | |moment d - z / r| ≤ (τ + δ) / r}) (fun d hz hd => ?_) Φ1).trans (by linarith [free (z / r)])
    have b := abs_le.mp (hd 1)
    rw [h1] at b
    have hz : |Untimed.reading K P (d 1) - z| ≤ τ := hz
    have c := abs_le.mp hz
    show |moment d - z / r| ≤ (τ + δ) / r
    have : moment d - z / r = (moment d * r - z) / r := by field_simp
    rw [this, abs_div, abs_of_pos r0]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [b.1, b.2, c.1, c.2], by linarith [b.1, b.2, c.1, c.2]⟩) r0.le
end quantum

section clocks
open Dials Restful Ringed Weighty
open Untimed (ladder)
open Portrait (State)

section law
variable {R ρ E : ℝ} {e : ℝ → ℝ} {ψ p G L : ℝ → ℝ → ℝ} (w : Weather R ρ E e ψ p G L)
include w

/-- **Two clocks at rest in a spacetime that does not change.** The state has the given total energy, practically nothing changes in it, and the readings of the clocks have the ratio of their rates. -/
theorem tied {x y : ℝ} (hx : x ∈ Set.Icc ρ R) (hy : y ∈ Set.Icc ρ R) {r k : ℝ} (r0 : 0 < r) (k0 : 0 < k) (k1 : k ≤ 1) (h0 : ∀ t, rate ψ G x t = k * r) (h1 : ∀ t, rate ψ G y t = r) {u : ℝ} (room : u < L 0 R) {κ η δ τ : ℝ} (κ0 : 0 < κ) (η0 : 0 < η) (δ0 : 0 < δ) (τ0 : 0 ≤ τ) :
    ∃ P, 0 < P ∧ ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∃ ν, 0 < ν ∧ |ν - (L 0 R - u)| ≤ η ∧ ∃ Φ : Whole (State (Fin n)) 2 K, ‖Φ‖ = 1 ∧
      ∑ l, ‖account (lightAt w.wide e n s) (fun j => rateAt w.wide n s (![x, y] j)) (s ^ 2) (u + ν) (ladder K P l) (Φ l)‖ ^ 2 ≤ κ ^ 2 ∧
      (∀ t, ‖(lawful (light_at_self w.wide e n s) (fun j => rate_at_self w.wide n s (![x, y] j)) (s ^ 2) (u + ν) K P).go t Φ - Φ‖ ≤ κ * |t|) ∧
      1 - η ≤ chance {d | |Untimed.reading K P (d 0) - k * Untimed.reading K P (d 1)| ≤ 2 * δ} Φ ∧
      ∀ z, chance {d | |Untimed.reading K P (d 1) - z| ≤ τ} Φ ≤ η := by
  have g0 : ∀ T, ∫ t in (0 : ℝ)..T, rate ψ G (![x, y] 0) t = T * (k * r) := fun T => by
    rw [show (fun t => rate ψ G (![x, y] 0) t) = fun _ => k * r from funext h0, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have g1 : ∀ T, ∫ t in (0 : ℝ)..T, rate ψ G (![x, y] 1) t = T * r := fun T => by
    rw [show (fun t => rate ψ G (![x, y] 1) t) = fun _ => r from funext h1, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have inside : ∀ j, ![x, y] j ∈ Set.Icc ρ R := fun j => by
    fin_cases j
    · exact hx
    · exact hy
  obtain ⟨P, P0, all⟩ := weighty w inside 0 (I := Fin 0) (σ' := fun i => i.elim0) (fun i => i.elim0) room κ0 (half_pos η0) δ0 (τ := (τ + δ) / r) (by positivity)
  refine ⟨P, P0, (all.and (eventually_gt_atTop 0)).mono fun K hK => hK.1.mono fun n hn => hn.mono fun s hs => ?_⟩
  obtain ⟨ν, ν0, hν, Φ, Φ1, energy, still, moment, -, near, free, -⟩ := hs
  exact ⟨ν, ν0, hν.trans (half_le_self η0.le), Φ, Φ1, energy, still, pair hK.2 r0 k0 k1 η0 δ0 Φ1 (fun d => g0 (moment d)) (fun d => g1 (moment d)) near free⟩
end law

variable {μ ρ R : ℝ} (ρ0 : 0 < ρ) (ρR : ρ ≤ R) (μ0 : 0 ≤ μ)
include μ0
/-- **Heavy clocks tell each other how heavy they are.** Two clocks sit at the distances `x < y`, inside matter with the weight `μ`. There is a state of the clocks and the waves together with a given total energy in which practically nothing changes. In it the readings of the two clocks are tied to each other: the inner one shows the reading of the outer one times `exp (-Standing.drag μ ρ x y)`. No reading is preferred. By `Standing.heavier` the factor falls strictly with the weight. -/
theorem felt {x y : ℝ} (hx : ρ ≤ x) (xy : x < y) (hy : y ≤ R) {u : ℝ} (room : u < Standing.L μ ρ R R) {κ η δ τ : ℝ} (κ0 : 0 < κ) (η0 : 0 < η) (δ0 : 0 < δ) (τ0 : 0 ≤ τ) :
    ∃ P, 0 < P ∧ ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∃ ν, 0 < ν ∧ |ν - (Standing.L μ ρ R R - u)| ≤ η ∧ ∃ Φ : Whole (State (Fin n)) 2 K, ‖Φ‖ = 1 ∧
      ∑ l, ‖account (lightAt (ρ0.trans_le ρR) (Standing.e μ ρ R) n s) (fun j => rateAt (ρ0.trans_le ρR) n s (![x, y] j)) (s ^ 2) (u + ν) (ladder K P l) (Φ l)‖ ^ 2 ≤ κ ^ 2 ∧
      (∀ t, ‖(lawful (light_at_self (ρ0.trans_le ρR) (Standing.e μ ρ R) n s) (fun j => rate_at_self (ρ0.trans_le ρR) n s (![x, y] j)) (s ^ 2) (u + ν) K P).go t Φ - Φ‖ ≤ κ * |t|) ∧
      1 - η ≤ chance {d | |Untimed.reading K P (d 0) - Real.exp (-Standing.drag μ ρ x y) * Untimed.reading K P (d 1)| ≤ 2 * δ} Φ ∧
      ∀ z, chance {d | |Untimed.reading K P (d 1) - z| ≤ τ} Φ ≤ η := by
  obtain ⟨E, w⟩ := Standing.weather (R := R) ρ0 ρR μ0
  have k1 : Real.exp (-Standing.drag μ ρ x y) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact intervalIntegral.integral_nonneg xy.le fun z hz => by
      have z0 : 0 ≤ z := ρ0.le.trans (hx.trans hz.1)
      have := Standing.a_pos (ρ := ρ) μ0 z0
      positivity
  exact tied w ⟨hx, xy.le.trans hy⟩ ⟨hx.trans xy.le, hy⟩ (Real.exp_pos _) (Real.exp_pos _) k1 (fun t => Standing.ratio ρ0 x y t) (fun _ => rfl) room κ0 η0 δ0 τ0
end clocks

#print axioms chance_sum
#print axioms either
#print axioms pair
#print axioms tied
#print axioms felt
end Told
