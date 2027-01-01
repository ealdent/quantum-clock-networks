import Inquanta
import Eachpart

/- **With the full interaction the atom has to go up and down.** An atom with two levels acts on one wave of a field through the full interaction: the step of the atom up or down, times the sum of the lowering operator of the wave and its reverse. Nothing is left out and no frequency is chosen. Take any state that never changes, in which the other waves have fixed numbers of quanta and the energy left for the atom and the wave is that of many quanta. It is a mixture of histories. In them the wave goes on, the atom obeys Schrödinger's equation in the moving wave, and the chance to find the atom up changes in time (`goes_up`). Without the condition on the other waves, the same holds for each part of the state with fixed numbers of quanta in the other waves and enough energy (`goes_up_any`). The state has a sharp strength of the wave, because its number of quanta is tied to its energy (`sharp_strength`). The size of the change comes from `Backforth.must`. -/
namespace Goesup
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap MeasureTheory
open OneTime (turn turn_norm turn_add)
open Inlight (Evolves drive)
open Stored (Store only only_inner only_at same at_add at_smul)
open Waveclocks (Field energy hand hand_at take beside beside_at law)
open Truecounts (root root_nonneg root_le_one dim dim_at dim_small hand_small norm_le_at at_sub)
open Truelight (glow sharp_light)
open Lawstands (Two level beats)
open Movedatom (upper)
open Populated (shown)
open Inquanta
open Eachpart (part unit_of part_rests part_fixed part_pattern)

section numbers

/-- Two roots are near if the numbers are near and one of them is not small. -/
theorem sqrt_close {x y σ : ℝ} (x0 : 0 ≤ x) (s0 : 0 < σ) (hy : σ ≤ y) : |√x - √y| * √σ ≤ |x - y| := by
  have y0 : 0 ≤ y := s0.le.trans hy
  have e : x - y = (√x - √y) * (√x + √y) := by
    have a := Real.mul_self_sqrt x0
    have b := Real.mul_self_sqrt y0
    linear_combination -a + b
  rw [e, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg x, Real.sqrt_le_sqrt hy]) (abs_nonneg _)

/-- **The strength follows from the number of quanta, and this from the energy.** The energy `e` is at least the share `σ` of the energy of `N` quanta. Then the strength of `m` quanta differs from one fixed number by at most the distance of the energy of `m` quanta from `e`, in the right units. -/
theorem root_close {N : ℕ} (m : ℕ) {F σ e : ℝ} (N0 : N ≠ 0) (F0 : 0 < F) (s0 : 0 < σ) (s1 : σ ≤ 1) (he : F * (σ * N) ≤ e) : |root N m - √(min (e / (F * N)) 1)| ≤ |e - F * m| / (F * N * √σ) := by
  have Np : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero N0
  have r : root N m = √(min ((m : ℝ) / N) 1) := by
    rw [root, Nat.cast_min, ← min_div_div_right Np.le, div_self Np.ne']
  have ylo : σ ≤ min (e / (F * N)) 1 := le_min (by rw [le_div_iff₀ (by positivity)]; linarith) s1
  have h := sqrt_close (x := min ((m : ℝ) / N) 1) (le_min (by positivity) zero_le_one) s0 ylo
  have d : |min ((m : ℝ) / N) 1 - min (e / (F * N)) 1| ≤ |e - F * m| / (F * N) := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    refine le_of_eq ?_
    rw [show (m : ℝ) / N - e / (F * N) = -((e - F * m) / (F * N)) by field_simp; ring, abs_neg, abs_div, abs_of_pos (show (0 : ℝ) < F * N by positivity)]
  rw [r, le_div_iff₀ (by positivity), ← mul_assoc, mul_comm _ (F * (N : ℝ)), mul_assoc]
  calc F * N * (|√(min ((m : ℝ) / N) 1) - √(min (e / (F * N)) 1)| * √σ) ≤ F * N * (|e - F * m| / (F * N)) := mul_le_mul_of_nonneg_left (h.trans d) (by positivity)
    _ = |e - F * m| := by field_simp

/-- A whole power of an even turn. -/
theorem turn_pow (x : ℝ) (m : ℕ) : turn x ^ m = turn (m * x) := by
  rw [turn, turn, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **The numbers of the proof.** For a time `T`, an error `ε` and a bound `M₀` there are a number of steps `L`, a bound `η` for the change of the strength, and a number of quanta `N₁`, such that all errors of the theorem are at most `ε`. -/
theorem numbers {a T ε C F S : ℝ} (M₀ : ℕ) (T0 : 0 ≤ T) (e0 : 0 < ε) (F0 : 0 < F) (S0 : 0 < S) : ∃ (L : ℕ) (η θ : ℝ) (N₁ : ℕ), L ≠ 0 ∧ 0 < η ∧ 0 < θ ∧ (∀ N : ℕ, N₁ ≤ N → N ≠ 0 ∧ √(1 / (N : ℝ)) ≤ η ∧ C / (F * N * S) ≤ θ) ∧
    2 / √(L : ℝ) ≤ θ ∧ L * η ≤ θ ∧ T * (|a| * (2 * (L * η))) ≤ θ ∧ (14 * |a| + 6 * M₀ + 4) * θ ≤ ε := by
  have D0 : 0 < 14 * |a| + 6 * (M₀ : ℝ) + 4 := by positivity
  set θ : ℝ := ε / (14 * |a| + 6 * M₀ + 4) with hθ
  have θ0 : 0 < θ := by positivity
  obtain ⟨L, hL⟩ := exists_nat_gt ((2 / θ) ^ 2)
  have L0 : (0 : ℝ) < L := lt_of_le_of_lt (sq_nonneg _) hL
  have L1 : L ≠ 0 := by rintro rfl; simp at L0
  have B0 : 0 < 2 * T * |a| + 1 := by positivity
  set η : ℝ := θ / (L * (2 * T * |a| + 1)) with hη
  have η0 : 0 < η := by positivity
  obtain ⟨N₁, hN⟩ := exists_nat_gt (max (1 / η ^ 2) (C / (F * S * θ)))
  have Lη : L * η = θ / (2 * T * |a| + 1) := by rw [hη]; field_simp
  refine ⟨L, η, θ, N₁, L1, η0, θ0, fun N hN' => ?_, ?_, ?_, ?_, ?_⟩
  · have big : max (1 / η ^ 2) (C / (F * S * θ)) < N := hN.trans_le (by exact_mod_cast hN')
    have Np : (0 : ℝ) < N := lt_of_le_of_lt (le_max_of_le_left (by positivity)) big
    refine ⟨by rintro rfl; simp at Np, ?_, ?_⟩
    · rw [Real.sqrt_le_left η0.le, one_div_le Np (by positivity)]
      exact ((le_max_left _ _).trans big.le)
    · rw [div_le_iff₀ (by positivity)]
      have := (le_max_right (1 / η ^ 2) (C / (F * S * θ))).trans big.le
      rw [div_le_iff₀ (by positivity)] at this
      linarith
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr L0), mul_comm, ← div_le_iff₀ θ0]
    exact Real.le_sqrt_of_sq_le hL.le
  · rw [Lη]
    exact div_le_self θ0.le (by linarith [mul_nonneg (mul_nonneg zero_le_two T0) (abs_nonneg a)])
  · rw [Lη, show T * (|a| * (2 * (θ / (2 * T * |a| + 1)))) = θ * (2 * T * |a|) / (2 * T * |a| + 1) by ring, div_le_iff₀ B0]
    nlinarith
  · rw [hθ]
    exact le_of_eq (mul_div_cancel₀ _ D0.ne')

end numbers

section general
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [InnerProductSpace ℂ V] [CompleteSpace V] in
/-- If a hand points nearly at `z`, then `m` steps of it point nearly at the power `z ^ m`. -/
theorem pow_near [NormedSpace ℂ V] {b : V →L[ℂ] V} (small : ‖b‖ ≤ 1) {z : ℂ} (z1 : ‖z‖ ≤ 1) (v : V) (m : ℕ) : ‖(b ^ m) v - z ^ m • v‖ ≤ m * ‖b v - z • v‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : (b ^ (m + 1)) v - z ^ (m + 1) • v = z ^ m • (b v - z • v) + b ((b ^ m) v - z ^ m • v) := by
      rw [pow_succ', ContinuousLinearMap.mul_apply, map_sub, map_smul, smul_sub, smul_smul, pow_succ]
      abel
    have a1 : ‖z ^ m • (b v - z • v)‖ ≤ ‖b v - z • v‖ := by
      rw [norm_smul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) z1)
    have a2 : ‖b ((b ^ m) v - z ^ m • v)‖ ≤ m * ‖b v - z • v‖ := ((b.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) small)).trans ih
    rw [e]
    refine (norm_add_le _ _).trans ?_
    push_cast
    linarith

/-- **What is tied to a power of a hand that moves, changes.** The hand `h` points nearly at `z j` in the parts `φ j` and nearly at `z j * turn x` in the parts `φ' j`. The connection of the quantity `P` with `m` steps of the hand is `c` in both, up to `r`. Then what `P` shows has changed, in the sum over the parts, by at least the size of `c` times the way that the power of the hand has gone. -/
theorem moved {J : Type*} [Fintype J] {h P : V →L[ℂ] V} (hs : ‖h‖ ≤ 1) (sym : adjoint P = P) (small : ‖P‖ ≤ 1) {φ φ' : J → V} {z : J → ℂ} {x y r : ℝ} {c : ℂ} (m : ℕ) (one : ∑ j, ‖φ j‖ ^ 2 = 1) (one' : ∑ j, ‖φ' j‖ ^ 2 = 1) (z1 : ∀ j, ‖z j‖ = 1) (y0 : 0 ≤ y)
    (goes : ∑ j, ‖h (φ j) - z j • φ j‖ ^ 2 ≤ y ^ 2) (goes' : ∑ j, ‖h (φ' j) - (z j * turn x) • φ' j‖ ^ 2 ≤ y ^ 2)
    (tie : ‖∑ j, ⟪φ j, adjoint (h ^ m) (P (φ j))⟫_ℂ - c‖ ≤ r) (tie' : ‖∑ j, ⟪φ' j, adjoint (h ^ m) (P (φ' j))⟫_ℂ - c‖ ≤ r) :
    ‖c‖ * (2 * |Real.sin (m * x / 2)|) - 2 * (m * y + r) ≤ ∑ j, |(⟪φ' j, P (φ' j)⟫_ℂ).re - (⟪φ j, P (φ j)⟫_ℂ).re| := by
  have real : ∀ v : V, ⟪v, P v⟫_ℂ = ((⟪v, P v⟫_ℂ).re : ℂ) := fun v => by
    have r : conj ⟪v, P v⟫_ℂ = ⟪v, P v⟫_ℂ := by rw [inner_conj_symm, ← adjoint_inner_right, sym]
    exact (Complex.conj_eq_iff_re.mp r).symm
  have up : ∀ (ψ : J → V) (q : J → ℂ), (∀ j, ‖q j‖ = 1) → ∑ j, ‖h (ψ j) - q j • ψ j‖ ^ 2 ≤ y ^ 2 → ∑ j, ‖(h ^ m) (ψ j) - q j ^ m • ψ j‖ ^ 2 ≤ (m * y) ^ 2 := fun ψ q q1 g => by
    rw [mul_pow]
    refine (Finset.sum_le_sum fun j _ => ?_).trans ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left g (sq_nonneg _)))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (pow_near hs (q1 j).le (ψ j) m) 2
  have g := up φ z z1 goes
  have g' : ∑ j, ‖(h ^ m) (φ' j) - (z j ^ m * turn x ^ m) • φ' j‖ ^ 2 ≤ (m * y) ^ 2 :=
    (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [mul_pow])).trans (up φ' (fun j => z j * turn x) (fun j => by rw [norm_mul, z1, turn_norm, one_mul]) goes')
  have t := Swings.change (b := h ^ m) (P := P) (p := 1) (z := fun j => z j ^ m) (u := turn x ^ m) one one' (fun j => by rw [norm_pow, z1, one_pow]) (by rw [norm_pow, turn_norm, one_pow]) (mul_nonneg (Nat.cast_nonneg m) y0) small g g' tie tie'
  have e : ∀ j, ‖⟪φ' j, P (φ' j)⟫_ℂ - ⟪φ j, P (φ j)⟫_ℂ‖ = |(⟪φ' j, P (φ' j)⟫_ℂ).re - (⟪φ j, P (φ j)⟫_ℂ).re| := fun j => by
    rw [real (φ' j), real (φ j), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, Complex.ofReal_re]
  rw [Finset.sum_congr rfl fun j _ => e j, turn_pow, Swings.way, mul_one] at t
  exact t

end general

section general'
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The size of a real multiple. -/
theorem real_smul_norm (c : ℝ) (x : V) : ‖(c : ℂ) • x‖ = |c| * ‖x‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- A power of an operator of size at most one has size at most one. -/
theorem pow_small {b : V →L[ℂ] V} (small : ‖b‖ ≤ 1) (m : ℕ) : ‖b ^ m‖ ≤ 1 := by
  induction m with
  | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ m ih => rw [pow_succ]; exact (norm_mul_le _ _).trans (mul_le_one₀ ih (norm_nonneg _) small)

end general'

section field
variable {κ : Type*} [Countable κ] {f : κ → ℝ} {k : κ} {ω a E : ℝ} {N : κ → ℕ} {U : ℝ → Field κ Two ≃ₗᵢ[ℂ] Field κ Two} {Φ : Field κ Two}

omit [Countable κ] in
/-- **The force of the moving wave on the atom.** It is the full step of the atom times twice the real part of the moving number. So it is the force of a classical wave that swings, with nothing left out. -/
theorem full_force (a : ℝ) (f : κ → ℝ) (k : κ) (c : κ → ℂ) (t : ℝ) : drive (fun _ => flip a) (fun i => -f i) {k} c t = ((2 * (c k * turn (-f k * t)).re : ℝ) : ℂ) • flip a := by
  rw [drive, Finset.sum_singleton, map_smulₛₗ, flip_sym, ← add_smul, Complex.add_conj]

/-- The energy of the atom and of the interaction is at most `|ω| + 2 |a|`. -/
theorem force_small (ω a : ℝ) (N : κ → ℕ) (k : κ) {Φ : Field κ Two} (one : ‖Φ‖ = 1) : ‖(ω : ℂ) • beside upper Φ + glow (fun _ => flip a) N {k} Φ‖ ≤ |ω| + 2 * |a| := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [real_smul_norm]
    have h := ((beside (κ := κ) upper).le_opNorm Φ).trans (mul_le_mul_of_nonneg_right ((Atomlight.beside_norm upper).trans upper_small) (norm_nonneg _))
    rw [one, mul_one] at h
    exact mul_le_of_le_one_right (abs_nonneg _) h
  · have h := glow_small (flip a) N k Φ
    rw [one, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (flip_small a) zero_le_two)

/-- At each pattern, the distance of the strength from one fixed number is at most what the energy of the atom and of the interaction give there, in the right units. -/
theorem strength_at (hU : Evolves (law f (beats ω)) U fun _ => glow (fun _ => flip a) N {k}) (rest : ∀ t, U t Φ = turn (-E * t) • Φ) {n₀ : κ →₀ ℕ} (fixed : ∀ n, Φ n ≠ 0 → ∀ i, i ≠ k → n i = n₀ i) {σ : ℝ} (s0 : 0 < σ) (s1 : σ ≤ 1) (f0 : 0 < f k) (N0 : N k ≠ 0) (hE : f k * (σ * N k) ≤ E - energy f (n₀.erase k)) (n : κ →₀ ℕ) :
    ‖(dim k (N k) Φ - ((√(min ((E - energy f (n₀.erase k)) / (f k * N k)) 1) : ℝ) : ℂ) • Φ) n‖ ≤ 1 / (f k * N k * √σ) * ‖((ω : ℂ) • beside upper Φ + glow (fun _ => flip a) N {k} Φ) n‖ := by
  have Np : (0 : ℝ) < N k := by exact_mod_cast Nat.pos_of_ne_zero N0
  have K0 : 0 < f k * N k * √σ := mul_pos (mul_pos f0 Np) (Real.sqrt_pos.mpr s0)
  rw [at_sub, dim_at, at_smul, ← sub_smul, ← Complex.ofReal_sub, real_smul_norm]
  by_cases z : Φ n = 0
  · rw [z, norm_zero, mul_zero]
    exact mul_nonneg (one_div_nonneg.mpr K0.le) (norm_nonneg _)
  · have en : energy f n = energy f (n₀.erase k) + n k * f k := by
      conv_lhs => rw [rung_of (fixed n z)]
      rw [rung_energy]
    have c := root_close (n k) N0 f0 s0 s1 hE
    rw [← balance hU rest n, real_smul_norm, en]
    calc _ ≤ |E - energy f (n₀.erase k) - f k * n k| / (f k * N k * √σ) * ‖Φ n‖ := mul_le_mul_of_nonneg_right c (norm_nonneg _)
      _ = _ := by rw [show E - (energy f (n₀.erase k) + n k * f k) = E - energy f (n₀.erase k) - f k * n k by ring]; ring

/-- **In a state that never changes the strength of the wave is sharp.** The state has the energy `E`, and all waves except `k` have fixed numbers of quanta. The energy that is left for the atom and the wave `k` is at least the share `σ` of the energy of `N k` quanta. The energy of the atom and of the interaction is at most `|ω| + 2 |a|`. So the number of quanta in the wave is fixed up to this, and the strength of the wave is one number up to an error that goes down like `1 / N k`. -/
theorem sharp_strength (hU : Evolves (law f (beats ω)) U fun _ => glow (fun _ => flip a) N {k}) (one : ‖Φ‖ = 1) (rest : ∀ t, U t Φ = turn (-E * t) • Φ) {n₀ : κ →₀ ℕ} (fixed : ∀ n, Φ n ≠ 0 → ∀ i, i ≠ k → n i = n₀ i) {σ : ℝ} (s0 : 0 < σ) (s1 : σ ≤ 1) (f0 : 0 < f k) (N0 : N k ≠ 0) (hE : f k * (σ * N k) ≤ E - energy f (n₀.erase k)) :
    ‖dim k (N k) Φ - ((√(min ((E - energy f (n₀.erase k)) / (f k * N k)) 1) : ℝ) : ℂ) • Φ‖ ≤ (|ω| + 2 * |a|) / (f k * N k * √σ) := by
  have Np : (0 : ℝ) < N k := by exact_mod_cast Nat.pos_of_ne_zero N0
  have K0 : 0 < f k * N k * √σ := mul_pos (mul_pos f0 Np) (Real.sqrt_pos.mpr s0)
  refine (norm_le_at (strength_at hU rest fixed s0 s1 f0 N0 hE)).trans ?_
  rw [one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (force_small ω a N k one) K0.le

section anymatter
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {R : ℝ → W ≃ₗᵢ[ℂ] W} {g P : W →L[ℂ] W} {f : κ → ℝ} {k : κ} {N : κ → ℕ} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {Φ : Field κ W}

/-- **The level of the matter changes in the histories.** The parts `χ j` are moved by `U`. At the times zero and `t` the hand of the wave `k` points at `w j k` and at `w j k` turned on, up to `y`, and the parts together show what `Φ` shows, up to `2 ν`. `P` is a quantity of the matter that can be measured. Then what `P` shows has changed by at least the size of the connection of `P` with `m` steps of the hand in `Φ`, times the way that these steps have gone. -/
theorem level_moves (sym : adjoint P = P) (small : ‖P‖ ≤ 1) (m : ℕ) {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} (w1 : ∀ j i, ‖w j i‖ = 1) (sum : ∑ j, ‖χ j‖ ^ 2 = 1) {t y ν : ℝ} (y0 : 0 ≤ y) (ν0 : 0 ≤ ν)
    (g0 : ∑ j, ‖hand k (U 0 (χ j)) - w j k • U 0 (χ j)‖ ^ 2 ≤ y ^ 2) (g1 : ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ y ^ 2)
    (same : ∀ s, s = 0 ∨ s = t → ∀ B : Field κ W →L[ℂ] Field κ W, B * adjoint (hand (W := W) k) = adjoint (hand (W := W) k) * B → ‖∑ j, ⟪U s (χ j), B (U s (χ j))⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ 2 * ν * ‖B‖) :
    ‖⟪Φ, adjoint (hand (κ := κ) (W := W) k ^ m) (beside P Φ)⟫_ℂ‖ * (2 * |Real.sin (m * f k * t / 2)|) - 2 * (m * y + 2 * ν) ≤ ∑ j, |shown P (U t (χ j)) - shown P (U 0 (χ j))| := by
  have len : ∀ s, ∑ j, ‖U s (χ j)‖ ^ 2 = 1 := fun s => by simpa only [LinearIsometryEquiv.norm_map] using sum
  have hs : ‖hand (κ := κ) (W := W) k‖ ≤ 1 := Waveclocks.swap_small _ _
  have sym' : adjoint (beside (κ := κ) P) = beside P := by rw [Atomlight.beside_star, sym]
  have small' : ‖beside (κ := κ) P‖ ≤ 1 := (Atomlight.beside_norm P).trans small
  have Xc : (adjoint (hand (κ := κ) (W := W) k ^ m) * beside P) * adjoint (hand (W := W) k) = adjoint (hand (W := W) k) * (adjoint (hand (κ := κ) (W := W) k ^ m) * beside P) := by
    rw [← star_eq_adjoint, ← star_eq_adjoint, star_pow]
    refine (((Commute.refl (star (hand (κ := κ) (W := W) k))).pow_left m).mul_left ?_).eq
    rw [star_eq_adjoint, Travels.hand_take]
    exact Waveclocks.beside_put P _
  have X1 : ‖adjoint (hand (κ := κ) (W := W) k ^ m) * beside P‖ ≤ 1 := by
    refine (norm_mul_le _ _).trans (mul_le_one₀ ?_ (norm_nonneg _) small')
    rw [LinearIsometryEquiv.norm_map]
    exact pow_small hs m
  have ties : ∀ s, s = 0 ∨ s = t → ‖∑ j, ⟪U s (χ j), adjoint (hand (κ := κ) (W := W) k ^ m) (beside P (U s (χ j)))⟫_ℂ - ⟪Φ, adjoint (hand (κ := κ) (W := W) k ^ m) (beside P Φ)⟫_ℂ‖ ≤ 2 * ν := fun s hs =>
    (same s hs _ Xc).trans (mul_le_of_le_one_right (by positivity) X1)
  have r := moved (V := Field κ W) (h := hand k) (P := beside P) (x := -f k * t) hs sym' small' m (len 0) (len t) (fun j => w1 j k) y0 g0 g1 (ties 0 (Or.inl rfl)) (ties t (Or.inr rfl))
  rw [show (m : ℝ) * (-f k * t) / 2 = -(m * f k * t / 2) by ring, Real.sin_neg, abs_neg] at r
  exact r

/-- **The histories for one wave and given numbers, with matter of any kind.** This is `Truelight.sharp_light` for one wave, together with the change of a quantity `P` of the matter that can be measured. `m` is any number of steps of the hand. -/
theorem goes_at [DecidableEq κ] (hU : Evolves (law f R) U fun _ => glow (fun _ => g) N {k}) (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (sym : adjoint P = P) (small : ‖P‖ ≤ 1) (m : ℕ)
    {L : ℕ} (hL : L ≠ 0) {η T : ℝ} (hη : √(1 / (N k : ℝ)) ≤ η) (n0 : 0 ≤ η) (T0 : 0 ≤ T) {ρ : ℝ} (ρ1 : |ρ| ≤ 1) {δ : ℝ} (d0 : 0 ≤ δ) (near : ‖dim k (N k) Φ - (ρ : ℂ) • Φ‖ ≤ δ) {G ν y z : ℝ} (hG : ‖g‖ ≤ G) (hν : ν = T * (G * (2 * (L * η)))) (hy : y = 2 / √(L : ℝ) + 2 * ν) (hz : z = δ + L * η + 2 * ν) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), (∀ j i, ‖w j i‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ y ^ 2) ∧
      (∑ j, ‖dim k (N k) (U t (χ j)) - (ρ : ℂ) • U t (χ j)‖ ^ 2 ≤ z ^ 2) ∧
      (∀ B : Field κ W →L[ℂ] Field κ W, B * adjoint (hand (W := W) k) = adjoint (hand (W := W) k) * B → ‖∑ j, ⟪U t (χ j), B (U t (χ j))⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ 2 * ν * ‖B‖) ∧
      (∀ μ : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (μ j) (drive (fun _ => g) (fun i => -f i) {k} fun i => ρ * w j i)) → ∑ j, ‖U t (χ j) - law f (μ j) t (χ j)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2) ∧
      ‖⟪Φ, adjoint (hand (κ := κ) (W := W) k ^ m) (beside P Φ)⟫_ℂ‖ * (2 * |Real.sin (m * f k * t / 2)|) - 2 * (m * y + 2 * ν) ≤ ∑ j, |shown P (U t (χ j)) - shown P (U 0 (χ j))| := by
  have mem : k ∈ ({k} : Finset κ) := Finset.mem_singleton_self k
  have G0 : 0 ≤ G := (norm_nonneg g).trans hG
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := sharp_light (f := f) (R := R) (fun _ => g) N {k} hU one rest hL (η := η) (T := T) (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hη) n0 T0 (ρ := fun _ => ρ) (fun _ => ρ1) d0 (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact near) (G := G) (by rw [Finset.sum_singleton]; exact hG) hν hy hz
  refine ⟨J, i, χ, w, w1, sum, fun t t0 tT => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := all t t0 tT
  have h3' : ∀ s, 0 ≤ s → s ≤ T → ∀ B : Field κ W →L[ℂ] Field κ W, B * adjoint (hand (W := W) k) = adjoint (hand (W := W) k) * B → ‖∑ j, ⟪U s (χ j), B (U s (χ j))⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ 2 * ν * ‖B‖ := fun s s0 sT B hB =>
    (all s s0 sT).2.2.1 B fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hB
  refine ⟨h1 k mem, h2 k mem, h3' t t0 tT, h4, ?_⟩
  have ν0 : 0 ≤ ν := by rw [hν]; positivity
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have g0 := (all 0 le_rfl T0).1 k mem
  simp only [mul_zero, show turn 0 = 1 by simp [turn], mul_one] at g0
  refine level_moves sym small m w1 sum y0 ν0 g0 (h1 k mem) fun s hs => ?_
  rcases hs with rfl | rfl
  · exact h3' 0 le_rfl T0
  · exact h3' s t0 tT

/-- **What happens in the histories of a state of matter and one wave.** The state `Φ` is a mixture of the histories `χ j`. The matter has the law `R` of its own, it does `g` when it takes a quantum out of the wave `k` and when it gives one back, and `P` is a quantity of the matter. The wave has the position `w j k` on its circle at the time zero and the strength `ρ`. `m` is a whole number, and `c` is a positive number. All statements hold for all times `t` from zero to `T` and up to the error `ε`, and the time `t` is the same in all of them. -/
structure Updown (f : κ → ℝ) (k : κ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (g P : W →L[ℂ] W) (N : κ → ℕ) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (Φ : Field κ W) (T c ε ρ : ℝ) (m : ℕ) {J : Type} [Fintype J] (χ : J → Field κ W) (w : J → κ → ℂ) : Prop where
  /-- In each history every wave has a position on its circle at the time zero. -/
  phases : ∀ j i, ‖w j i‖ = 1
  /-- The chances of the histories add up to one. -/
  chances : ∑ j, ‖χ j‖ ^ 2 = 1
  /-- Taken together, the histories show at every time what the state shows, for everything that leaves the reversed hand of the wave alone. This is everything about the matter and the other waves, and also the products of the reversed hand with such quantities. -/
  same : ∀ t, 0 ≤ t → t ≤ T → ∀ X : Field κ W →L[ℂ] Field κ W, X * adjoint (hand (W := W) k) = adjoint (hand (W := W) k) * X → ‖∑ j, ⟪U t (χ j), X (U t (χ j))⟫_ℂ - ⟪Φ, X Φ⟫_ℂ‖ ≤ ε * ‖X‖
  /-- The wave goes on at its own frequency. -/
  light : ∀ t, 0 ≤ t → t ≤ T → ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ ε ^ 2
  /-- The strength of the wave is `ρ` in all histories and at all times. -/
  strength : ∀ t, 0 ≤ t → t ≤ T → ∑ j, ‖dim k (N k) (U t (χ j)) - (ρ : ℂ) • U t (χ j)‖ ^ 2 ≤ ε ^ 2
  /-- The matter obeys Schrödinger's equation with the force of the moving wave. For the atom with the full interaction the force is the full step of the atom times `2 ρ` times the real part of the moving position (`full_force`). Such laws `μ j` of the matter exist (`Lawstands.wave_laws`). -/
  obeys : ∀ t, 0 ≤ t → t ≤ T → ∀ μ : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (μ j) (drive (fun _ => g) (fun i => -f i) {k} fun i => ρ * w j i)) → ∑ j, ‖U t (χ j) - law f (μ j) t (χ j)‖ ^ 2 ≤ (t * ε) ^ 2
  /-- **What `P` shows goes up and down.** From the time zero to the time `t` it changes by at least `c |sin (m f k t / 2)|`, added up over the histories. The chances of the histories are contained in `shown`. For the atom, `P` asks whether it is up. -/
  moves : ∀ t, 0 ≤ t → t ≤ T → c * |Real.sin (m * f k * t / 2)| - ε ≤ ∑ j, |shown P (U t (χ j)) - shown P (U 0 (χ j))|

/-- **The histories with all errors at most `ε`, for matter of any kind.** The connection of `P` with `m` steps of the hand is at least `c` in the state `Φ`, and the strength of the wave is `ρ` up to `δ` in `Φ`. The numbers `L`, `η` and `θ` are as `numbers` gives them. -/
theorem goes_any [DecidableEq κ] (hU : Evolves (law f R) U fun _ => glow (fun _ => g) N {k}) (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) (sym : adjoint P = P) (small : ‖P‖ ≤ 1) {m M₀ : ℕ} (mM : m ≤ M₀) {c : ℝ} (hc : c ≤ ‖⟪Φ, adjoint (hand (κ := κ) (W := W) k ^ m) (beside P Φ)⟫_ℂ‖)
    {L : ℕ} (hL : L ≠ 0) {η θ T ε : ℝ} (T0 : 0 ≤ T) (η0 : 0 ≤ η) (hη : √(1 / (N k : ℝ)) ≤ η) {ρ : ℝ} (ρ1 : |ρ| ≤ 1) {δ : ℝ} (d0 : 0 ≤ δ) (near : ‖dim k (N k) Φ - (ρ : ℂ) • Φ‖ ≤ δ) {G : ℝ} (hG : ‖g‖ ≤ G) (θ0 : 0 < θ) (hδ : δ ≤ θ)
    (e1 : 2 / √(L : ℝ) ≤ θ) (e2 : L * η ≤ θ) (e3 : T * (G * (2 * (L * η))) ≤ θ) (e4 : (14 * G + 6 * M₀ + 4) * θ ≤ ε) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), Updown f k R g P N U Φ T (2 * c) ε ρ m χ w := by
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := goes_at hU one rest sym small m hL hη η0 T0 ρ1 d0 near hG rfl rfl rfl
  have G0 : 0 ≤ G := (norm_nonneg g).trans hG
  have a0' : 0 ≤ G * θ := mul_nonneg G0 θ0.le
  have M0' : 0 ≤ (M₀ : ℝ) * θ := mul_nonneg (Nat.cast_nonneg _) θ0.le
  have A : 14 * (G * θ) + 6 * (M₀ * θ) + 4 * θ ≤ ε := by linarith
  have ν0 : 0 ≤ T * (G * (2 * (L * η))) := by positivity
  have y3 : 2 / √(L : ℝ) + 2 * (T * (G * (2 * (L * η)))) ≤ 3 * θ := by linarith
  have z4 : δ + L * η + 2 * (T * (G * (2 * (L * η)))) ≤ 4 * θ := by linarith
  have y0 : 0 ≤ 2 / √(L : ℝ) + 2 * (T * (G * (2 * (L * η)))) := by positivity
  refine ⟨J, i, χ, w, w1, sum, fun t t0 tT X hX => ?_, fun t t0 tT => ?_, fun t t0 tT => ?_, fun t t0 tT μ hμ => ?_, fun t t0 tT => ?_⟩
  · exact ((all t t0 tT).2.2.1 X hX).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg X))
  · exact ((all t t0 tT).1).trans (pow_le_pow_left₀ y0 (by linarith) 2)
  · exact ((all t t0 tT).2.1).trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  · refine ((all t t0 tT).2.2.2.1 μ hμ).trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ t0) 2)
    have : 2 * G * (2 / √(L : ℝ) + 2 * (T * (G * (2 * (L * η)))) + (δ + L * η + 2 * (T * (G * (2 * (L * η)))))) ≤ 2 * G * (7 * θ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · have r := (all t t0 tT).2.2.2.2
    have my : (m : ℝ) * (2 / √(L : ℝ) + 2 * (T * (G * (2 * (L * η))))) ≤ M₀ * (3 * θ) := mul_le_mul (by exact_mod_cast mM) y3 y0 (Nat.cast_nonneg _)
    have cs := mul_le_mul_of_nonneg_right hc (show 0 ≤ 2 * |Real.sin (m * f k * t / 2)| by positivity)
    linarith

end anymatter

/-- The size of the connection of "up" with `m` steps of the hand, in numbers of quanta. -/
theorem tie_norm {n₀ : κ →₀ ℕ} (fixed : ∀ n, Φ n ≠ 0 → ∀ i, i ≠ k → n i = n₀ i) (m : ℕ) : ‖⟪Φ, adjoint (hand (κ := κ) (W := Two) k ^ m) (beside upper Φ)⟫_ℂ‖ = ‖∑' n, conj (Φ (rung n₀ k n) true) * Φ (rung n₀ k (n + m)) true‖ := by
  rw [tie_back fixed, RCLike.norm_conj]

end field

/-- **With the full interaction, the atom goes up and down in every state that never changes.** An atom with two levels and the frequency `ω ≠ 0` acts on one wave of the frequency `f₀` through the full interaction with the strength `a ≠ 0`: the step of the atom up or down, times the lowering operator of the wave plus its reverse. No frequency is chosen to fit, no part of the interaction is left out, and there is no third wave. Fix a share `σ` between zero and one. Then there are a positive number `c₀` and a whole number `M₀`, which depend only on `f₀`, `ω`, `a` and `σ`, with the following property. For every time `T` and every error `ε` there is a number `N₁` such that the following holds for every field with any other waves, if the wave `k` is measured in units of `N k ≥ N₁` quanta.

Take any state `Φ` of length one that never changes. It has an energy `E` (`sharp_energy`). Let all waves except `k` have fixed numbers of quanta, and let the energy that is left for the atom and the wave `k` be at least the share `σ` of the energy of `N k` quanta. Then `Φ` is a mixture of finitely many histories in the sense of `Updown`: the wave goes on with a strength `ρ ≥ √σ`, the atom obeys Schrödinger's equation in the moving wave with the full force, and the chance to find the atom up changes from the time zero to the time `t` by at least `c₀ |sin (m f₀ t / 2)| - ε`, for a whole number `m` between one and `M₀`. -/
theorem goes_up {f₀ ω a σ : ℝ} (f0 : 0 < f₀) (w0 : ω ≠ 0) (a0 : a ≠ 0) (s0 : 0 < σ) (s1 : σ ≤ 1) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ : ℕ, ∀ {T ε : ℝ}, 0 ≤ T → 0 < ε → ∃ N₁ : ℕ,
    ∀ {κ : Type*} [Countable κ] [DecidableEq κ] {f : κ → ℝ} {k : κ} {N : κ → ℕ} {U : ℝ → Field κ Two ≃ₗᵢ[ℂ] Field κ Two} {Φ : Field κ Two} {n₀ : κ →₀ ℕ} {E : ℝ},
      f k = f₀ → N₁ ≤ N k → Evolves (law f (beats ω)) U (fun _ => glow (fun _ => flip a) N {k}) → ‖Φ‖ = 1 → (∀ t, U t Φ = turn (-E * t) • Φ) → (∀ n, Φ n ≠ 0 → ∀ i, i ≠ k → n i = n₀ i) → f₀ * (σ * N k) ≤ E - energy f (n₀.erase k) →
      ∃ (m : ℕ) (ρ : ℝ) (J : Type) (_ : Fintype J) (χ : J → Field κ Two) (w : J → κ → ℂ), 1 ≤ m ∧ m ≤ M₀ ∧ √σ ≤ ρ ∧ ρ ≤ 1 ∧ Updown f k (beats ω) (flip a) upper N U Φ T c₀ ε ρ m χ w := by
  obtain ⟨c, c0, M₀, N₀, must⟩ := Backforth.must f0 w0 a0 s0 s1
  refine ⟨2 * c, by positivity, M₀, fun {T ε} T0 e0 => ?_⟩
  obtain ⟨L, η, θ, N₂, L1, η0, θ0, large, e1, e2, e3, e4⟩ := numbers (a := a) (C := |ω| + 2 * |a|) (F := f₀) (S := √σ) M₀ T0 e0 f0 (Real.sqrt_pos.mpr s0)
  refine ⟨max N₀ N₂, fun {κ} _ _ {f k N U Φ n₀ E} fk big hU one rest fixed hE => ?_⟩
  subst fk
  obtain ⟨N0, hη, hδ⟩ := large (N k) ((le_max_right _ _).trans big)
  obtain ⟨m, m1, mM, hm⟩ := must (N k) ((le_max_left _ _).trans big) _ _ _ (ladder hU one rest fixed) hE
  have Np : (0 : ℝ) < N k := by exact_mod_cast Nat.pos_of_ne_zero N0
  have ρ0 : √σ ≤ √(min ((E - energy f (n₀.erase k)) / (f k * N k)) 1) := Real.sqrt_le_sqrt (le_min (by rw [le_div_iff₀ (mul_pos f0 Np)]; linarith) s1)
  have ρ1 : √(min ((E - energy f (n₀.erase k)) / (f k * N k)) 1) ≤ 1 := Real.sqrt_le_one.mpr (min_le_right _ _)
  have d0 : 0 ≤ (|ω| + 2 * |a|) / (f k * N k * √σ) := div_nonneg (by positivity) (mul_nonneg (mul_nonneg f0.le Np.le) (Real.sqrt_nonneg _))
  have near := sharp_strength hU one rest fixed s0 s1 f0 N0 hE
  have step1 := goes_any (W := Two) (R := beats ω) (g := flip a) (P := upper) (Φ := Φ) hU
  have hc : c ≤ ‖⟪Φ, adjoint (hand (κ := κ) (W := Two) k ^ m) (beside upper Φ)⟫_ℂ‖ := hm.trans_eq (tie_norm fixed m).symm
  have ρa : |√(min ((E - energy f (n₀.erase k)) / (f k * N k)) 1)| ≤ 1 := abs_le.mpr ⟨by linarith [Real.sqrt_nonneg (min ((E - energy f (n₀.erase k)) / (f k * N k)) 1)], ρ1⟩
  have step2 := step1 one (fun t => ⟨_, rest t⟩) upper_sym upper_small (m := m) (M₀ := M₀) mM (c := c) hc (L := L) L1 (η := η) (θ := θ) (T := T) (ε := ε) T0 η0.le hη (ρ := √(min ((E - energy f (n₀.erase k)) / (f k * N k)) 1)) ρa (δ := (|ω| + 2 * |a|) / (f k * N k * √σ)) d0 near (G := |a|) (flip_small a)
  have step3 := step2 θ0 hδ
  obtain ⟨J, i, χ, w, H⟩ := step3 e1 e2 e3 e4
  exact ⟨m, _, J, i, χ, w, m1, mM, ρ0, ρ1, H⟩

/-- **The same without any condition on the other waves.** Now the waves other than `k` need not have fixed numbers of quanta in the state `Φ`, and `Φ` need not have the length one. `Φ` never changes and has the energy `E`. It is the sum of its parts `part k r Φ`, one for each pattern `r` of quanta of the other waves. The parts are at right angles (`part_apart`), their squared lengths add up to that of `Φ` (`parts_all`), and for every quantity that does not change the quanta of the other waves `Φ` shows the sum of what the parts show (`parts_show`). Each part never changes and has the energy `E` (`part_rests`).

Take a part that is not zero, and in which the energy left for the atom and the wave `k` is at least the share `σ` of the energy of `N k` quanta. Divide it by its length. Then it is a mixture of histories in which the atom goes up and down, exactly as in `goes_up`. The numbers `c₀` and `M₀` are the same for all parts. The whole number `m`, the strength `ρ` and the histories may differ from part to part. Nothing is said about the parts with less energy for the atom and the wave `k`. -/
theorem goes_up_any {f₀ ω a σ : ℝ} (f0 : 0 < f₀) (w0 : ω ≠ 0) (a0 : a ≠ 0) (s0 : 0 < σ) (s1 : σ ≤ 1) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ : ℕ, ∀ {T ε : ℝ}, 0 ≤ T → 0 < ε → ∃ N₁ : ℕ,
    ∀ {κ : Type*} [Countable κ] [DecidableEq κ] {f : κ → ℝ} {k : κ} {N : κ → ℕ} {U : ℝ → Field κ Two ≃ₗᵢ[ℂ] Field κ Two} {Φ : Field κ Two} {E : ℝ},
      f k = f₀ → N₁ ≤ N k → Evolves (law f (beats ω)) U (fun _ => glow (fun _ => flip a) N {k}) → (∀ t, U t Φ = turn (-E * t) • Φ) → ∀ r : κ →₀ ℕ, part k r Φ ≠ 0 → f₀ * (σ * N k) ≤ E - energy f r →
      ∃ (m : ℕ) (ρ : ℝ) (J : Type) (_ : Fintype J) (χ : J → Field κ Two) (w : J → κ → ℂ), 1 ≤ m ∧ m ≤ M₀ ∧ √σ ≤ ρ ∧ ρ ≤ 1 ∧ Updown f k (beats ω) (flip a) upper N U (((‖part k r Φ‖⁻¹ : ℝ) : ℂ) • part k r Φ) T c₀ ε ρ m χ w := by
  obtain ⟨c₀, c0, M₀, h⟩ := goes_up f0 w0 a0 s0 s1
  refine ⟨c₀, c0, M₀, fun {T ε} T0 e0 => ?_⟩
  obtain ⟨N₁, h⟩ := h T0 e0
  refine ⟨N₁, fun {κ} _ _ {f k N U Φ E} fk big hU rest r ne hE => ?_⟩
  have one := unit_of ne
  have rest' := part_rests hU rest r ((‖part k r Φ‖⁻¹ : ℝ) : ℂ)
  have fixed : ∀ n, (((‖part k r Φ‖⁻¹ : ℝ) : ℂ) • part k r Φ) n ≠ 0 → ∀ i, i ≠ k → n i = r i := fun n h => part_fixed n h
  have hE' : f₀ * (σ * N k) ≤ E - energy f (r.erase k) := by rw [part_pattern ne]; exact hE
  exact h fk big hU one rest' fixed hE'

#print axioms sqrt_close
#print axioms root_close
#print axioms turn_pow
#print axioms numbers
#print axioms pow_near
#print axioms moved
#print axioms real_smul_norm
#print axioms pow_small
#print axioms full_force
#print axioms force_small
#print axioms strength_at
#print axioms sharp_strength
#print axioms level_moves
#print axioms goes_at
#print axioms goes_any
#print axioms tie_norm
#print axioms goes_up
#print axioms goes_up_any
end Goesup
