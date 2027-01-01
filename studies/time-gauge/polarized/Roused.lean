import Forever
import Weighty

/- **Time from heavy clocks between moving waves, with nothing assumed about the solution.** Put waves on any number of rings between the axis and a mirror, in any shape and with any speeds, and heavy clocks of any weight on the rings. The only condition is that the speed of light at the mirror is positive at the start. Then the waves and the clocks have a motion for all times. The quantum theory of the same rings has a state with a given total energy in which practically nothing changes. In this state the clocks show their proper times in this motion for one common moment, no moment is special, and the rates of the clocks on all rings are those at this moment. The weight of the clocks sets the waves in motion even if there are none at the start. -/
namespace Roused
open Filter Topology Escort Rings Sturdy Ringed Joined Restful Dials Forever
open Untimed (ladder)
open Marked (spread)
open Portrait (State)

section motion
variable {d : ℝ} (d0 : 0 < d) {n : ℕ} {μ : Fin n → ℝ} (μ0 : ∀ i, 0 ≤ μ i) {ψ p : ℝ → Fin n → ℝ} (h : Rolls d (ext μ) ψ p)

include d0 μ0 in
theorem laid : Laid ((n + 1) * d) (d / 2) ((∑ i, μ i) / d) d n (ext μ) where
  thin := d0
  size := le_rfl
  apart := half_pos d0
  bound := div_nonneg (Finset.sum_nonneg fun i _ => μ0 i) d0.le
  light := fun i => by
    unfold ext
    split_ifs
    · exact μ0 _
    · exact le_rfl
  heavy := fun i => by
    rw [div_mul_cancel₀ _ d0.ne']
    unfold ext
    split_ifs with q
    · exact Finset.single_le_sum (f := μ) (fun i _ => μ0 i) (Finset.mem_univ _)
    · exact Finset.sum_nonneg fun i _ => μ0 i
  far := fun i _ => by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) d0.le]

include h

theorem flows : Continuous fun t => (ψ t, p t) := (continuous_pi fun i => continuous_iff_continuousAt.mpr fun t => (h.high i t).continuousAt).prodMk (continuous_pi fun i => continuous_iff_continuousAt.mpr fun t => (h.fast i t).continuousAt)

theorem rate_flows (i : ℕ) : Continuous fun t => slow d n (ext (ψ t)) (ext (p t)) i := by
  have a := (slow_flows (d := d) (n := n) i).comp (flows h)
  exact a

omit h in
include d0 in
theorem tame {B : ℝ} (B0 : 0 ≤ B) {x y : Fin n → ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : Even (B + 2 * B / d + 4 * B / d ^ 2) d n (ext x) (ext y) := by
  have e : ∀ {x : Fin n → ℝ}, ‖x‖ ≤ B → ∀ j, |ext x j| ≤ B := fun {x} hx j => by
    unfold ext
    split_ifs
    · exact (norm_le_pi_norm x _).trans hx
    · rwa [abs_zero]
  have b1 := e hx
  have b2 := e hy
  have k1 : 0 ≤ 2 * B / d := by positivity
  have k2 : 0 ≤ 4 * B / d ^ 2 := by positivity
  have two : ∀ {x y : ℝ}, |x| ≤ B → |y| ≤ B → |x - y| ≤ 2 * B := fun hx hy => (abs_sub _ _).trans (by linarith)
  have small : 2 * B ≤ (B + 2 * B / d + 4 * B / d ^ 2) * d := by
    have : 2 * B / d * d = 2 * B := div_mul_cancel₀ _ d0.ne'
    linarith [mul_nonneg B0 d0.le, mul_nonneg k2 d0.le, add_mul (B + 2 * B / d) (4 * B / d ^ 2) d, add_mul B (2 * B / d) d]
  have up : 0 ≤ B + 2 * B / d + 4 * B / d ^ 2 := by linarith
  have fast : B ≤ B + 2 * B / d + 4 * B / d ^ 2 := by linarith
  suffices bent : ∀ j : ℕ, |((j : ℝ) + 1) * (ext x (j + 1) - ext x j) - j * (ext x j - ext x (j - 1))| ≤ (B + 2 * B / d + 4 * B / d ^ 2) * wt d j by
    exact ⟨up, ext_out _ le_rfl, ext_out _ le_rfl, fun j _ => (two (b1 _) (b1 _)).trans small, fun j _ => bent j, fun j _ => (b2 j).trans fast, fun j _ => (two (b2 _) (b2 _)).trans small⟩
  intro j
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have a1 : |((j : ℝ) + 1) * (ext x (j + 1) - ext x j)| ≤ (j + 1) * (2 * B) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (two (b1 _) (b1 _)) (by positivity)
  have a2 : |(j : ℝ) * (ext x j - ext x (j - 1))| ≤ j * (2 * B) := by
    rw [abs_mul, abs_of_nonneg j0]
    exact mul_le_mul_of_nonneg_left (two (b1 _) (b1 _)) j0
  refine (abs_sub _ _).trans ((add_le_add a1 a2).trans ?_)
  have w := wt_pos d0 j
  have : 4 * B / d ^ 2 * wt d j = (j + 1) * (2 * B) + j * (2 * B) := by
    unfold wt
    field_simp
    ring
  have s1 := mul_nonneg B0 w.le
  have s2 := mul_nonneg k1 w.le
  rw [add_mul, add_mul, this]
  linarith

include d0 in
/-- Until any time the waves on the rings have a bound. -/
theorem even (Z : ℝ) : ∃ M, ∀ t ∈ Set.Icc 0 Z, Even M d n (ext (ψ t)) (ext (p t)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Z)).exists_bound_of_continuousOn (flows h).continuousOn
  exact ⟨_, fun t ht => tame d0 (le_max_right C 0) ((norm_fst_le (ψ t, p t)).trans ((hC t ht).trans (le_max_left C 0))) ((norm_snd_le (ψ t, p t)).trans ((hC t ht).trans (le_max_left C 0)))⟩

include d0 μ0

/-- **The weight of a clock sets the waves in motion.** If there are no waves at the start and one clock has weight, the waves do not stay as they are. -/
theorem stirs (L0 : 0 < speed d n (ext μ) (ext (ψ 0)) (ext (p 0)) n) (flat : ψ 0 = 0) {i : Fin n} (heavy : 0 < μ i) : ∃ t, ψ t ≠ ψ 0 := by
  by_contra all
  push_neg at all
  have p0 : ∀ t, p t i = 0 := fun t => by
    have a := (h.high i t).unique ((hasDerivAt_const t (ψ 0 i)).congr_of_eventuallyEq (Eventually.of_forall fun t => congrFun (all t) i))
    rw [rise, ext_in] at a
    have b := ((no_halt d0 h (laid d0 μ0).light L0 t).1 (i + 1) i.2).1
    exact (mul_eq_zero.mp a).resolve_left (L0.trans_le b).ne'
  have a := (h.fast i 0).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t => p0 t))
  have z : ∀ j, ext (ψ 0) j = 0 := fun j => by
    rw [flat]
    unfold ext
    split_ifs <;> rfl
  have b : push d n (ext μ) (ext (ψ 0)) (ext (p 0)) i = μ i * slow d n (ext (ψ 0)) (ext (p 0)) i / 2 := by
    rw [push, flux, flux]
    simp only [z, sub_self, mul_zero, zero_add]
    rw [ext_in μ i]
  rw [b] at a
  have := div_pos (div_pos (mul_pos heavy (slow_pos (d := d) (n := n) (ext (ψ 0)) (ext (p 0)) i)) two_pos) (wt_pos d0 (i : ℕ))
  exact this.ne' a

omit d0 μ0 h in
/-- Without waves the speed of light at the mirror is one less the sum of the rest masses. So it is positive if the rest masses add up to less than one. -/
theorem flat_start : speed d n (ext μ) (ext (0 : Fin n → ℝ)) (ext (0 : Fin n → ℝ)) n = 1 - ∑ i, μ i := by
  have z : ∀ j, ext (0 : Fin n → ℝ) j = 0 := fun j => by
    unfold ext
    split_ifs <;> rfl
  have a : ∀ i, above d n (ext (0 : Fin n → ℝ)) (ext (0 : Fin n → ℝ)) i = 0 := fun i => Finset.sum_eq_zero fun j _ => by
    rw [swing, z, z]
    ring
  rw [speed, a, neg_zero, Real.exp_zero, ← Fin.sum_univ_eq_sum_range (fun i => ext μ i * slow d n (ext (0 : Fin n → ℝ)) (ext (0 : Fin n → ℝ)) i)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [ext_in, slow, a, z, neg_zero, sub_zero, Real.exp_zero, mul_one]

/-- **A quantum state follows the motion** of the waves and the heavy clocks until any time, if the scale is large. -/
theorem trails {Z e₀ : ℝ} (e0 : 0 < e₀) : ∀ᶠ s : ℝ in atTop, ∃ x : State (Fin n), ‖x‖ = 1 ∧ ∀ t ∈ Set.Icc 0 Z,
    (∀ i : Fin n, ‖rateOp d0 n s i.2.le ((sea d0 n (ext μ) s).go t x) - (slow d n (ext (ψ t)) (ext (p t)) i : ℂ) • (sea d0 n (ext μ) s).go t x‖ ≤ e₀) ∧
      ‖lightOp d0 n (ext μ) s ((sea d0 n (ext μ) s).go t x) - (speed d n (ext μ) (ext (ψ 0)) (ext (p 0)) n : ℂ) • (sea d0 n (ext μ) s).go t x‖ ≤ e₀ := by
  have la := laid d0 μ0
  obtain ⟨M, ev⟩ := even d0 h Z
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * apartC ((n + 1) * d) (d / 2) ((∑ i, μ i) / d) M := ⟨_, rfl⟩
  have E0 := la.bound
  have R0 := la.wide
  by_cases Z0 : 0 ≤ Z
  swap
  · refine (eventually_gt_atTop 0).mono fun s s0 => ?_
    obtain ⟨x, x1, -⟩ := escorted (tuned d0 n) (fun i => wt_pos d0 i) (rings_force (n := n) d0 (ext μ)) h.high h.fast (C := 0) (δ := 0) (Z := Z) le_rfl le_rfl (fun t t0 tZ => absurd (t0.trans tZ) Z0) s0
    exact ⟨x, x1, fun t ht => absurd (ht.1.trans ht.2) Z0⟩
  have M0 : 0 ≤ M := (ev 0 ⟨le_rfl, Z0⟩).good
  have r0 : 0 ≤ rateC ((n + 1) * d) (d / 2) M := by unfold rateC; positivity
  have l0 : 0 ≤ lightC ((n + 1) * d) (d / 2) ((∑ i, μ i) / d) M := by unfold lightC; positivity
  have A0 : 0 ≤ A := by rw [hA]; unfold apartC; positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = rateC ((n + 1) * d) (d / 2) M ^ 2 + lightC ((n + 1) * d) (d / 2) ((∑ i, μ i) / d) M ^ 2 := ⟨_, rfl⟩
  have Λ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  obtain ⟨W, hW⟩ : ∃ W, W = |(∑ k, (tuned d0 n).ω k) * spread (Fin n)| := ⟨_, rfl⟩
  have cs : Tendsto (fun s : ℝ => Λ * (Real.exp (A * Z) * (W / s ^ 2))) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := W)).div_atTop (tendsto_pow_atTop (two_ne_zero) (α := ℝ))).const_mul (Real.exp (A * Z))).const_mul Λ
  filter_upwards [cs.eventually_le_const (by positivity : 0 < e₀ ^ 2), eventually_gt_atTop 0] with s hs s0
  obtain ⟨x, x1, hx⟩ := escorted (tuned d0 n) (fun i => wt_pos d0 i) (rings_force (n := n) d0 (ext μ)) h.high h.fast (C := A) (δ := 0) (Z := Z) A0 le_rfl (fun t t0 tZ ψ' p' => by
    have w : ∀ j : ℕ, wt d j ≠ 0 := fun j => (wt_pos d0 j).ne'
    have k := steady la (ev t ⟨t0, tZ⟩) (v₀ := fun j => rise d n (ext μ) (ext (ψ t)) (ext (p t)) j) (u₀ := fun j => push d n (ext μ) (ext (ψ t)) (ext (p t)) j / wt d j) (by show rise d n (ext μ) (ext (ψ t)) (ext (p t)) n = 0; rw [rise, ext_out _ le_rfl, mul_zero]) (θ := 0) le_rfl (fun j _ => by simp) (fun j _ => by simp) (fun j _ => by rw [mul_div_cancel₀ _ (w j)]; simp) ψ' p'
    rw [hA]
    refine k.trans (le_of_eq ?_)
    ring) s0
  have main : ∀ t ∈ Set.Icc 0 Z, Λ * (Real.exp (A * t) * ((∑ k, (tuned d0 n).ω k) * spread (Fin n) / s ^ 2 + 0 * t)) + 0 ≤ e₀ ^ 2 := fun t ht => by
    rw [zero_mul, add_zero, add_zero]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ Λ0) hs
    have W0 : 0 ≤ W := by rw [hW]; exact abs_nonneg _
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by rw [hW]; exact le_abs_self _) (by positivity)) (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 A0)) (by positivity))
  refine ⟨x, x1, fun t ht => ⟨fun i => ?_, ?_⟩⟩
  · refine (sq_le_sq₀ (norm_nonneg _) e0.le).mp ((hx t ht.1 ht.2 _ (slow_calm (n := n) d0 i.2.le) _ Λ 0 Λ0 fun ψ' p' => ?_).trans (main t ht))
    have far : d / 2 ≤ ((i : ℕ) + 1 / 2 : ℝ) * d := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (i : ℕ)) d0.le]
    refine ((close la (ev t ht) ψ' p').1 i i.2.le far).trans ?_
    rw [add_zero, hΛ]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (Weighty.gap_pos d0 _ _)
  · rw [← light_same d0 h t]
    refine (sq_le_sq₀ (norm_nonneg _) e0.le).mp ((hx t ht.1 ht.2 _ (light_calm d0 n (ext μ)) _ Λ 0 Λ0 fun ψ' p' => ?_).trans (main t ht))
    refine ((close la (ev t ht) ψ' p').2).trans ?_
    rw [add_zero, hΛ]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (Weighty.gap_pos d0 _ _)
end motion

section whole
variable {d : ℝ} (d0 : 0 < d) {n : ℕ} {μ : Fin n → ℝ} (μ0 : ∀ i, 0 ≤ μ i)
include μ0

/-- The bounds for the rates and the speed of light do not depend on the scale. -/
theorem bounded : ∃ C, 0 ≤ C ∧ ∀ s : ℝ, (∀ i : Fin n, ‖rateOp d0 n s i.2.le‖ ≤ C) ∧ ‖lightOp d0 n (ext μ) s‖ ≤ C := by
  have la := laid d0 μ0
  have E0 := la.bound
  have R0 := la.wide
  have up : ∀ {Y X : ℝ}, 0 ≤ Y → 0 ≤ X → X ≤ 1 + (Y + 1) * X ∧ 1 + Y * X ≤ 1 + (Y + 1) * X := fun y x => ⟨by nlinarith [mul_nonneg y x], by nlinarith⟩
  have k := up (mul_nonneg R0.le E0) (Real.exp_pos ((n + 1) * d / (d / 2))).le
  refine ⟨_, (Real.exp_pos ((n + 1) * d / (d / 2))).le.trans k.1, fun s => ⟨fun i => (rate_le la i.2.le ?_).trans k.1, (light_le la).trans k.2⟩⟩
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (i : ℕ)) d0.le]

variable {ψ p : ℝ → Fin n → ℝ} (h : Rolls d (ext μ) ψ p)
include h

set_option maxHeartbeats 1000000 in
/-- A motion of the waves and the clocks gives a state in which nothing changes and in which the clocks show their times in this motion. -/
theorem going {a : ℝ} (ha : a = speed d n (ext μ) (ext (ψ 0)) (ext (p 0)) n) (a0 : 0 ≤ a) {m : ℕ} (place : Fin m → Fin n) (j₀ : Fin m) {u : ℝ} (room : u < a) {κ η δ τ : ℝ} (κ0 : 0 < κ) (η0 : 0 < η) (δ0 : 0 < δ) (τ0 : 0 ≤ τ) :
    ∃ P, 0 < P ∧ ∀ᶠ K : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∃ ν, 0 < ν ∧ |ν - (a - u)| ≤ η ∧ ∃ Φ : Whole (State (Fin n)) m K, ‖Φ‖ = 1 ∧
      ∑ l, ‖account (lightOp d0 n (ext μ) s) (fun j => rateOp d0 n s (place j).2.le) (s ^ 2) (u + ν) (ladder K P l) (Φ l)‖ ^ 2 ≤ κ ^ 2 ∧
      (∀ t, ‖(lawful (light_self d0 n (ext μ) s) (fun j => rate_self d0 n s (place j).2.le) (s ^ 2) (u + ν) K P).go t Φ - Φ‖ ≤ κ * |t|) ∧
      ∃ moment : (Fin m → Fin K) → ℝ, (∀ d, 0 ≤ moment d) ∧
        1 - η ≤ chance {q | q ∈ Untimed.near K P (fun j => ∫ t in (0 : ℝ)..moment q, slow d n (ext (ψ t)) (ext (p t)) (place j)) δ} Φ ∧ (∀ t, chance {q | |moment q - t| ≤ τ} Φ ≤ η) ∧
        ∀ i : Fin n, ∑ q, ‖rateOp d0 n s i.2.le (dial Φ q) - (slow d n (ext (ψ (moment q))) (ext (p (moment q))) i : ℂ) • dial Φ q‖ ^ 2 ≤ η := by
  obtain ⟨C, C0, bC⟩ := bounded d0 μ0
  obtain ⟨P, P0, Z, Z0, all⟩ := founded (r := fun j t => slow d n (ext (ψ t)) (ext (p t)) (place j)) (fun j => rate_flows h (place j)) (fun j t => slow_pos _ _ _) j₀ (f := fun (i : Fin n) t => slow d n (ext (ψ t)) (ext (p t)) i) (fun i => rate_flows h i) (fun i t => (slow_pos _ _ _).le) a0 room C0 κ0 η0 δ0 τ0
  refine ⟨P, P0, ?_⟩
  filter_upwards [all] with K ⟨e₀, e0, c₁, all⟩
  filter_upwards [trails d0 μ0 h (Z := Z) e0, (tendsto_pow_atTop (two_ne_zero) (α := ℝ)).eventually_ge_atTop c₁] with s ⟨x, x1, hx⟩ hs
  rw [← ha] at hx
  exact all (State (Fin n)) (sea d0 n (ext μ) s) x x1 (lightOp d0 n (ext μ) s) (light_self d0 n (ext μ) s) (s ^ 2) hs (sea_moves d0 n (ext μ) s) (fun j => rateOp d0 n s (place j).2.le) (fun j => rate_self d0 n s (place j).2.le) (fun i : Fin n => rateOp d0 n s i.2.le)
    (bC s).2 (fun j => (bC s).1 (place j)) (bC s).1 (fun t ht => (hx t ht).2) (fun t ht j => (hx t ht).1 (place j)) (fun t ht i => (hx t ht).1 i)

omit h in
/-- **Time from heavy clocks between moving waves.** Let the waves on the rings have any heights and speeds at the start, and let the clocks have any weights, such that the speed of light at the mirror is positive. Then the waves and the clocks have a motion for all times. Take dials on clocks at any rings, and a speed of light `u` for the whole that is less than what the waves and the rest masses leave. For any small errors there is a state `Φ` of the whole on which the total energy is zero up to `κ`, so that nothing changes. In this state the clocks show their proper times in the motion for one common moment, no moment is special, and the rates on all rings are those at this moment. -/
theorem roused (ψ₀ p₀ : Fin n → ℝ) {a : ℝ} (ha : a = speed d n (ext μ) (ext ψ₀) (ext p₀) n) (a0 : 0 ≤ a) : ∃ ψ p : ℝ → Fin n → ℝ, ψ 0 = ψ₀ ∧ p 0 = p₀ ∧ Rolls d (ext μ) ψ p ∧
    ∀ {m : ℕ} (place : Fin m → Fin n) (_ : Fin m) {u : ℝ} (_ : u < a) {κ η δ τ : ℝ} (_ : 0 < κ) (_ : 0 < η) (_ : 0 < δ) (_ : 0 ≤ τ),
    ∃ P, 0 < P ∧ ∀ᶠ K : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∃ ν, 0 < ν ∧ |ν - (a - u)| ≤ η ∧ ∃ Φ : Whole (State (Fin n)) m K, ‖Φ‖ = 1 ∧
      ∑ l, ‖account (lightOp d0 n (ext μ) s) (fun j => rateOp d0 n s (place j).2.le) (s ^ 2) (u + ν) (ladder K P l) (Φ l)‖ ^ 2 ≤ κ ^ 2 ∧
      (∀ t, ‖(lawful (light_self d0 n (ext μ) s) (fun j => rate_self d0 n s (place j).2.le) (s ^ 2) (u + ν) K P).go t Φ - Φ‖ ≤ κ * |t|) ∧
      ∃ moment : (Fin m → Fin K) → ℝ, (∀ d, 0 ≤ moment d) ∧
        1 - η ≤ chance {q | q ∈ Untimed.near K P (fun j => ∫ t in (0 : ℝ)..moment q, slow d n (ext (ψ t)) (ext (p t)) (place j)) δ} Φ ∧ (∀ t, chance {q | |moment q - t| ≤ τ} Φ ≤ η) ∧
        ∀ i : Fin n, ∑ q, ‖rateOp d0 n s i.2.le (dial Φ q) - (slow d n (ext (ψ (moment q))) (ext (p (moment q))) i : ℂ) • dial Φ q‖ ^ 2 ≤ η := by
  obtain ⟨ψ, p, hψ, hp, h⟩ := rolls (n := n) d0 (ext μ) ψ₀ p₀
  exact ⟨ψ, p, hψ, hp, h, going d0 μ0 h (by rw [hψ, hp]; exact ha) a0⟩
end whole

#print axioms laid
#print axioms flows
#print axioms rate_flows
#print axioms tame
#print axioms even
#print axioms stirs
#print axioms flat_start
#print axioms trails
#print axioms bounded
#print axioms going
#print axioms roused
end Roused
