import Allmatter
import Goesup

/- **Matter of any kind changes in light, unless light leaves one of its states alone.** `Goesup` is about an atom with two levels. Here the matter has any finite number of independent states. Its law `R` has the energy `h`, and it acts on one wave `k` of a field: it does `g` when it takes a quantum out and the reverse of `g` when it gives one back. Light leaves no state of the matter alone (`Allmatter.Alone`). Take any state of matter and field that never changes, in which the other waves have fixed numbers of quanta and the energy left for the matter and the wave is that of many quanta. Then the chance to find the matter in some state `q` is tied to a power of the hand of the wave (`tied_state`, `tied`), and the state is a mixture of histories in which the wave goes on, the matter obeys Schrödinger's equation in the moving wave, and this chance changes in time (`moves_state`, `moves`). Without the condition on the other waves the same holds for each part of the state (`moves_any`). The size of the tie comes from `Allmatter.must_state`. -/
namespace Mattermoves
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap MeasureTheory
open OneTime (turn turn_norm turn_add)
open Inlight (Evolves drive)
open Stored (Store only only_inner only_at same at_add at_smul)
open Waveclocks (Field energy hand hand_at take beside beside_at law)
open Truecounts (root root_nonneg root_le_one dim dim_at dim_small hand_small norm_le_at at_sub)
open Truelight (glow)
open Atomlight (law_at law_back)
open Inquanta (rung rung_same rung_add rung_sub rung_inj rung_of rung_energy glow_at glow_small sq_sum hand_pow_at sharp_turn back_inner root_none)
open Goesup (Updown goes_any numbers root_close real_smul_norm)
open Eachpart (part unit_of part_rests part_fixed part_pattern)
open Allmatter (Alone ask ask_sym ask_small ask_inner)

variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
variable {f : κ → ℝ} {k : κ} {E : ℝ} {N : κ → ℕ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {h g : W →L[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {Φ : Field κ W}

/-- **A state of matter and field that never changes has one energy.** The law of the matter is continuous in time and does the same at every time. The law of the whole only multiplies the state by a number. Then this number turns at a fixed rate `E`, the energy. -/
theorem sharp_energy (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (hU : Evolves (law f R) U fun _ => glow (fun _ => g) N {k}) (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) : ∃ E : ℝ, ∀ t, U t Φ = turn (-E * t) • Φ :=
  sharp_turn (V := Field κ W) (Lawstands.steady (Lawstands.field_group group) hU) (Lawstands.law_cont (Lawstands.field_cont cont) hU Φ) one rest

/-- **The equation of the energy, pattern by pattern.** The law `R` of the matter has the energy `h`, and `H` is any additional energy of matter and field. In a state with the energy `E`, the energy of the matter and the additional energy do at each pattern what the difference between `E` and the energy of the quanta does. -/
theorem balance {H : Field κ W →L[ℂ] Field κ W} (hU : Evolves (law f R) U fun _ => H) (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (rest : ∀ t, U t Φ = turn (-E * t) • Φ) (n : κ →₀ ℕ) :
    ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = H Φ n := by
  have t0 : turn 0 = 1 := by simp [turn]
  have U0 : U 0 Φ = Φ := by rw [rest, mul_zero, t0, one_smul]
  have key : ∀ w : W, ⟪w, (R 0).symm (((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) - H Φ n)⟫_ℂ = 0 := fun w => by
    have d1 : HasDerivAt (fun t => ⟪only n w, (law f R t).symm (U t Φ)⟫_ℂ) ⟪only n w, -Complex.I • (law f R 0).symm (H (U 0 Φ))⟫_ℂ 0 :=
      ((innerSL ℂ (only n w)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hU.moves Φ 0)
    have e1 : (fun t => ⟪only n w, (law f R t).symm (U t Φ)⟫_ℂ) = fun t => turn ((energy f n - E) * t) * ⟪w, (R t).symm (Φ n)⟫_ℂ := funext fun t => by
      rw [only_inner, rest, map_smul, at_smul, law_back, Anyroom.turn_conj, inner_smul_right, inner_smul_right, ← mul_assoc, ← turn_add]
      congr 2
      ring
    have d2 : HasDerivAt (fun t => turn ((energy f n - E) * t) * ⟪w, (R t).symm (Φ n)⟫_ℂ) (Complex.I * ((energy f n - E : ℝ) : ℂ) * turn ((energy f n - E) * 0) * ⟪w, (R 0).symm (Φ n)⟫_ℂ + turn ((energy f n - E) * 0) * ⟪w, Complex.I • (R 0).symm (h (Φ n))⟫_ℂ) 0 :=
      (Anyroom.turn_moves (energy f n - E) 0).mul (((innerSL ℂ w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hh (Φ n) 0))
    rw [e1] at d1
    have u := d1.unique d2
    rw [U0, only_inner, at_smul, law_back, mul_zero, mul_zero, t0, map_one, one_smul] at u
    simp only [map_sub, map_smul, inner_sub_right, inner_smul_right] at u ⊢
    have i : Complex.I * (((E - energy f n : ℝ) : ℂ) * ⟪w, (R 0).symm (Φ n)⟫_ℂ - ⟪w, (R 0).symm (h (Φ n))⟫_ℂ - ⟪w, (R 0).symm (H Φ n)⟫_ℂ) = 0 := by
      push_cast at u ⊢
      linear_combination u
    exact (mul_eq_zero.mp i).resolve_left Complex.I_ne_zero
  have z := inner_self_eq_zero.mp (key _)
  exact sub_eq_zero.mp ((R 0).symm.map_eq_zero_iff.mp z)

/-- The equation of the energy between one number of quanta, the next and the one before. -/
theorem steps (hU : Evolves (law f R) U fun _ => glow (fun _ => g) N {k}) (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (rest : ∀ t, U t Φ = turn (-E * t) • Φ) (r : κ →₀ ℕ) (m : ℕ) :
    ((E - energy f (r.erase k) - f k * m : ℝ) : ℂ) • Φ (rung r k m) - h (Φ (rung r k m)) = (root (N k) (m + 1) : ℂ) • g (Φ (rung r k (m + 1))) + (root (N k) m : ℂ) • adjoint g (Φ (rung r k (m - 1))) := by
  have b := balance hU hh rest (rung r k m)
  rw [glow_at, rung_same, rung_add, rung_energy] at b
  have e : (root (N k) m : ℂ) • adjoint g (Φ (rung r k m - Finsupp.single k 1)) = (root (N k) m : ℂ) • adjoint g (Φ (rung r k (m - 1))) := by
    by_cases z : m = 0
    · rw [z, root_none, Complex.ofReal_zero, zero_smul, zero_smul]
    · rw [rung_sub r k z]
  rw [e] at b
  rw [← b, show E - energy f (r.erase k) - f k * m = E - (energy f (r.erase k) + m * f k) by ring]

/-- **The state in numbers of quanta.** The state `Φ` has the length one and the energy `E`, and all waves except `k` have fixed numbers of quanta, those of `n₀`. Its states of the matter at `m` quanta in the wave `k` obey the equations of `Allmatter.Sharp`, with the energy that is left for the matter and the wave `k`. -/
theorem ladder (hU : Evolves (law f R) U fun _ => glow (fun _ => g) N {k}) (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (one : ‖Φ‖ = 1) (rest : ∀ t, U t Φ = turn (-E * t) • Φ) {n₀ : κ →₀ ℕ} (fixed : ∀ n, Φ n ≠ 0 → ∀ i, i ≠ k → n i = n₀ i) :
    Allmatter.Sharp (f k) (E - energy f (n₀.erase k)) (N k) h g (fun m => Φ (rung n₀ k m)) := by
  obtain ⟨s, t⟩ := sq_sum Φ
  have sup : (Function.support fun n => ‖Φ n‖ ^ 2) ⊆ Set.range (rung n₀ k) := fun n hn => ⟨n k, (rung_of (fixed n fun z => hn (by simp [z]))).symm⟩
  refine ⟨s.comp_injective (rung_inj n₀ k), ?_, fun m => steps hU hh rest n₀ m⟩
  rw [(rung_inj n₀ k).tsum_eq sup, ← t, one, one_pow]

/-- **A quantity of the matter and a power of the hand.** In a state in which all waves except `k` have fixed numbers of quanta, the connection of the quantity `B` of the matter with `m` steps of the hand of the wave `k` is the sum of the connections of `B` between the states of the matter at numbers of quanta that differ by `m`. -/
theorem tie {n₀ : κ →₀ ℕ} (fixed : ∀ n, Φ n ≠ 0 → ∀ i, i ≠ k → n i = n₀ i) (B : W →L[ℂ] W) (m : ℕ) : ⟪Φ, (hand k ^ m) (beside B Φ)⟫_ℂ = ∑' n, ⟪Φ (rung n₀ k n), B (Φ (rung n₀ k (n + m)))⟫_ℂ := by
  rw [Inquanta.inner_sum]
  have sup : (Function.support fun n => ⟪Φ n, (hand k ^ m) (beside B Φ) n⟫_ℂ) ⊆ Set.range (rung n₀ k) := fun n hn => ⟨n k, (rung_of (fixed n fun z => hn (by simp [z]))).symm⟩
  rw [← (rung_inj n₀ k).tsum_eq sup]
  refine tsum_congr fun j => ?_
  rw [hand_pow_at, beside_at, rung_add]

/-- The same for the reverse of the power of the hand, for a quantity that can be measured. -/
theorem tie_back {n₀ : κ →₀ ℕ} (fixed : ∀ n, Φ n ≠ 0 → ∀ i, i ≠ k → n i = n₀ i) {B : W →L[ℂ] W} (sym : adjoint B = B) (m : ℕ) : ⟪Φ, adjoint (hand (W := W) k ^ m) (beside B Φ)⟫_ℂ = conj (∑' n, ⟪Φ (rung n₀ k n), B (Φ (rung n₀ k (n + m)))⟫_ℂ) := by
  have c : Commute (beside (κ := κ) B) (hand (W := W) k ^ m) := by
    rw [Travels.hand_take]
    exact (Waveclocks.beside_take (κ := κ) B _).pow_right m
  have sym' : adjoint (beside (κ := κ) B) = beside B := by rw [Atomlight.beside_star, sym]
  rw [back_inner _ _ c.eq sym' Φ, tie fixed]

/-- The size of the connection of `B` with `m` steps of the hand, in numbers of quanta. -/
theorem tie_norm {n₀ : κ →₀ ℕ} (fixed : ∀ n, Φ n ≠ 0 → ∀ i, i ≠ k → n i = n₀ i) {B : W →L[ℂ] W} (sym : adjoint B = B) (m : ℕ) : ‖⟪Φ, adjoint (hand (κ := κ) (W := W) k ^ m) (beside B Φ)⟫_ℂ‖ = ‖∑' n, ⟪Φ (rung n₀ k n), B (Φ (rung n₀ k (n + m)))⟫_ℂ‖ := by
  rw [tie_back fixed sym, RCLike.norm_conj]

/-- The energy of the matter and of the interaction is at most `‖h‖ + 2 ‖g‖`. -/
theorem force_small (h g : W →L[ℂ] W) (N : κ → ℕ) (k : κ) {Φ : Field κ W} (one : ‖Φ‖ = 1) : ‖beside h Φ + glow (fun _ => g) N {k} Φ‖ ≤ ‖h‖ + 2 * ‖g‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have a := ((beside (κ := κ) h).le_opNorm Φ).trans (mul_le_mul_of_nonneg_right (Atomlight.beside_norm h) (norm_nonneg _))
    rwa [one, mul_one] at a
  · have a := glow_small g N k Φ
    rwa [one, mul_one] at a

/-- At each pattern, the distance of the strength from one fixed number is at most what the energy of the matter and of the interaction give there, in the right units. -/
theorem strength_at (hU : Evolves (law f R) U fun _ => glow (fun _ => g) N {k}) (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (rest : ∀ t, U t Φ = turn (-E * t) • Φ) {n₀ : κ →₀ ℕ} (fixed : ∀ n, Φ n ≠ 0 → ∀ i, i ≠ k → n i = n₀ i) {σ : ℝ} (s0 : 0 < σ) (s1 : σ ≤ 1) (f0 : 0 < f k) (N0 : N k ≠ 0) (hE : f k * (σ * N k) ≤ E - energy f (n₀.erase k)) (n : κ →₀ ℕ) :
    ‖(dim k (N k) Φ - ((√(min ((E - energy f (n₀.erase k)) / (f k * N k)) 1) : ℝ) : ℂ) • Φ) n‖ ≤ 1 / (f k * N k * √σ) * ‖(beside h Φ + glow (fun _ => g) N {k} Φ) n‖ := by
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
    have b : (beside h Φ + glow (fun _ => g) N {k} Φ) n = ((E - energy f n : ℝ) : ℂ) • Φ n := by rw [at_add, beside_at, ← balance hU hh rest n, add_sub_cancel]
    rw [b, real_smul_norm, en]
    calc _ ≤ |E - energy f (n₀.erase k) - f k * n k| / (f k * N k * √σ) * ‖Φ n‖ := mul_le_mul_of_nonneg_right c (norm_nonneg _)
      _ = _ := by rw [show E - (energy f (n₀.erase k) + n k * f k) = E - energy f (n₀.erase k) - f k * n k by ring]; ring

/-- **In a state that never changes the strength of the wave is sharp.** The state has the energy `E`, and all waves except `k` have fixed numbers of quanta. The energy that is left for the matter and the wave `k` is at least the share `σ` of the energy of `N k` quanta. The energy of the matter and of the interaction is at most `‖h‖ + 2 ‖g‖`. So the number of quanta in the wave is fixed up to this, and the strength of the wave is one number up to an error that goes down like `1 / N k`. -/
theorem sharp_strength (hU : Evolves (law f R) U fun _ => glow (fun _ => g) N {k}) (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (one : ‖Φ‖ = 1) (rest : ∀ t, U t Φ = turn (-E * t) • Φ) {n₀ : κ →₀ ℕ} (fixed : ∀ n, Φ n ≠ 0 → ∀ i, i ≠ k → n i = n₀ i) {σ : ℝ} (s0 : 0 < σ) (s1 : σ ≤ 1) (f0 : 0 < f k) (N0 : N k ≠ 0) (hE : f k * (σ * N k) ≤ E - energy f (n₀.erase k)) :
    ‖dim k (N k) Φ - ((√(min ((E - energy f (n₀.erase k)) / (f k * N k)) 1) : ℝ) : ℂ) • Φ‖ ≤ (‖h‖ + 2 * ‖g‖) / (f k * N k * √σ) := by
  have Np : (0 : ℝ) < N k := by exact_mod_cast Nat.pos_of_ne_zero N0
  have K0 : 0 < f k * N k * √σ := mul_pos (mul_pos f0 Np) (Real.sqrt_pos.mpr s0)
  refine (norm_le_at (strength_at hU hh rest fixed s0 s1 f0 N0 hE)).trans ?_
  rw [one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (force_small h g N k one) K0.le

/-- **The chance of a state of the matter is tied to the wave.** The matter has finitely many independent states and the energy `h`, and it does `g` when it takes a quantum out of the wave of the frequency `f₀` and the reverse of `g` when it gives one back. Light leaves no state of the matter alone. Fix a share `σ` between zero and one. Then there are a positive number `c₀` and whole numbers `M₀` and `N₀`, which depend only on `f₀`, `h`, `g` and `σ`, with the following property, for every field with any other waves in which the wave `k` is measured in units of `N k ≥ N₀` quanta.

Take any state `Φ` of length one with one energy `E`. Let all waves except `k` have fixed numbers of quanta, and let the energy that is left for the matter and the wave `k` be at least the share `σ` of the energy of `N k` quanta. Then there is a state `q` of the matter of length one, such that the question whether the matter is in `q` is tied to `m` steps of the hand of the wave `k` by at least `c₀`, for a whole number `m` between one and `M₀`. -/
theorem tied_state [FiniteDimensional ℂ W] {f₀ σ : ℝ} (f0 : 0 < f₀) (no : ¬ Alone h g) (s0 : 0 < σ) (s1 : σ ≤ 1) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ N₀ : ℕ,
    ∀ {κ : Type*} [Countable κ] {f : κ → ℝ} {k : κ} {N : κ → ℕ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {Φ : Field κ W} {n₀ : κ →₀ ℕ} {E : ℝ},
      f k = f₀ → N₀ ≤ N k → (∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) → Evolves (law f R) U (fun _ => glow (fun _ => g) N {k}) → ‖Φ‖ = 1 → (∀ t, U t Φ = turn (-E * t) • Φ) → (∀ n, Φ n ≠ 0 → ∀ i, i ≠ k → n i = n₀ i) → f₀ * (σ * N k) ≤ E - energy f (n₀.erase k) →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ M₀ ∧ ∃ q : W, ‖q‖ = 1 ∧ c₀ ≤ ‖⟪Φ, adjoint (hand (κ := κ) (W := W) k ^ m) (beside (ask q) Φ)⟫_ℂ‖ := by
  obtain ⟨c, c0, M₀, N₀, must⟩ := Allmatter.must_state f0 no s0 s1
  refine ⟨c, c0, M₀, N₀, fun {κ} _ {f k N R U Φ n₀ E} fk big hh hU one rest fixed hE => ?_⟩
  subst fk
  obtain ⟨m, m1, mM, q, q1, hq⟩ := must (N k) big _ _ (ladder hU hh one rest fixed) hE
  refine ⟨m, m1, mM, q, q1, ?_⟩
  rw [tie_norm fixed (ask_sym q)]
  simpa only [ask_inner] using hq

/-- **A quantity of the matter is tied to the wave.** This is `tied_state` for a quantity `B` of the matter that is its own reverse and at most one in size. -/
theorem tied [FiniteDimensional ℂ W] {f₀ σ : ℝ} (f0 : 0 < f₀) (no : ¬ Alone h g) (s0 : 0 < σ) (s1 : σ ≤ 1) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ N₀ : ℕ,
    ∀ {κ : Type*} [Countable κ] {f : κ → ℝ} {k : κ} {N : κ → ℕ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {Φ : Field κ W} {n₀ : κ →₀ ℕ} {E : ℝ},
      f k = f₀ → N₀ ≤ N k → (∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) → Evolves (law f R) U (fun _ => glow (fun _ => g) N {k}) → ‖Φ‖ = 1 → (∀ t, U t Φ = turn (-E * t) • Φ) → (∀ n, Φ n ≠ 0 → ∀ i, i ≠ k → n i = n₀ i) → f₀ * (σ * N k) ≤ E - energy f (n₀.erase k) →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ M₀ ∧ ∃ B : W →L[ℂ] W, adjoint B = B ∧ ‖B‖ ≤ 1 ∧ c₀ ≤ ‖⟪Φ, adjoint (hand (κ := κ) (W := W) k ^ m) (beside B Φ)⟫_ℂ‖ := by
  obtain ⟨c, c0, M₀, N₀, all⟩ := tied_state (h := h) (g := g) f0 no s0 s1
  refine ⟨c, c0, M₀, N₀, fun {κ} _ {f k N R U Φ n₀ E} fk big hh hU one rest fixed hE => ?_⟩
  obtain ⟨m, m1, mM, q, q1, hq⟩ := all fk big hh hU one rest fixed hE
  exact ⟨m, m1, mM, ask q, ask_sym q, ask_small q1.le, hq⟩

/-- **Matter of any kind changes in every state that never changes, unless light leaves one of its states alone.** The matter has finitely many independent states and the energy `h`, and it acts on one wave of the frequency `f₀`: it does `g` when it takes a quantum out and the reverse of `g` when it gives one back. Light leaves no state of the matter alone. Fix a share `σ` between zero and one. Then there are a positive number `c₀` and a whole number `M₀`, which depend only on `f₀`, `h`, `g` and `σ`, with the following property. For every time `T` and every error `ε` there is a number `N₁` such that the following holds for every field with any other waves, if the wave `k` is measured in units of `N k ≥ N₁` quanta.

Take any state `Φ` of length one that never changes, with the energy `E`. Let all waves except `k` have fixed numbers of quanta, and let the energy that is left for the matter and the wave `k` be at least the share `σ` of the energy of `N k` quanta. Then there is a state `q` of the matter of length one, and `Φ` is a mixture of finitely many histories in the sense of `Goesup.Updown`: the wave goes on with a strength `ρ ≥ √σ`, the matter obeys Schrödinger's equation in the moving wave, and the chance to find the matter in the state `q` changes from the time zero to the time `t` by at least `c₀ |sin (m f₀ t / 2)| - ε`, for a whole number `m` between one and `M₀`. -/
theorem moves_state [FiniteDimensional ℂ W] {f₀ σ : ℝ} (f0 : 0 < f₀) (no : ¬ Alone h g) (s0 : 0 < σ) (s1 : σ ≤ 1) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ : ℕ, ∀ {T ε : ℝ}, 0 ≤ T → 0 < ε → ∃ N₁ : ℕ,
    ∀ {κ : Type*} [Countable κ] [DecidableEq κ] {f : κ → ℝ} {k : κ} {N : κ → ℕ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {Φ : Field κ W} {n₀ : κ →₀ ℕ} {E : ℝ},
      f k = f₀ → N₁ ≤ N k → (∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) → Evolves (law f R) U (fun _ => glow (fun _ => g) N {k}) → ‖Φ‖ = 1 → (∀ t, U t Φ = turn (-E * t) • Φ) → (∀ n, Φ n ≠ 0 → ∀ i, i ≠ k → n i = n₀ i) → f₀ * (σ * N k) ≤ E - energy f (n₀.erase k) →
      ∃ (m : ℕ) (ρ : ℝ) (q : W) (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), 1 ≤ m ∧ m ≤ M₀ ∧ √σ ≤ ρ ∧ ρ ≤ 1 ∧ ‖q‖ = 1 ∧ Updown f k R g (ask q) N U Φ T c₀ ε ρ m χ w := by
  obtain ⟨c, c0, M₀, N₀, tie⟩ := tied_state (h := h) (g := g) f0 no s0 s1
  refine ⟨2 * c, by positivity, M₀, fun {T ε} T0 e0 => ?_⟩
  obtain ⟨L, η, θ, N₂, L1, η0, θ0, large, e1, e2, e3, e4⟩ := numbers (a := ‖g‖) (C := ‖h‖ + 2 * ‖g‖) (F := f₀) (S := √σ) M₀ T0 e0 f0 (Real.sqrt_pos.mpr s0)
  refine ⟨max N₀ N₂, fun {κ} _ _ {f k N R U Φ n₀ E} fk big hh hU one rest fixed hE => ?_⟩
  obtain ⟨m, m1, mM, q, q1, hc⟩ := tie fk ((le_max_left _ _).trans big) hh hU one rest fixed hE
  subst fk
  obtain ⟨N0, hη, hδ⟩ := large (N k) ((le_max_right _ _).trans big)
  have Np : (0 : ℝ) < N k := by exact_mod_cast Nat.pos_of_ne_zero N0
  have ρ0 : √σ ≤ √(min ((E - energy f (n₀.erase k)) / (f k * N k)) 1) := Real.sqrt_le_sqrt (le_min (by rw [le_div_iff₀ (mul_pos f0 Np)]; linarith) s1)
  have ρ1 : √(min ((E - energy f (n₀.erase k)) / (f k * N k)) 1) ≤ 1 := Real.sqrt_le_one.mpr (min_le_right _ _)
  have d0 : 0 ≤ (‖h‖ + 2 * ‖g‖) / (f k * N k * √σ) := div_nonneg (by positivity) (mul_nonneg (mul_nonneg f0.le Np.le) (Real.sqrt_nonneg _))
  have near := sharp_strength hU hh one rest fixed s0 s1 f0 N0 hE
  have ρa : |√(min ((E - energy f (n₀.erase k)) / (f k * N k)) 1)| ≤ 1 := abs_le.mpr ⟨by linarith [Real.sqrt_nonneg (min ((E - energy f (n₀.erase k)) / (f k * N k)) 1)], ρ1⟩
  have step2 := goes_any (W := W) (R := R) (g := g) (P := ask q) (Φ := Φ) hU one (fun t => ⟨_, rest t⟩) (ask_sym q) (ask_small q1.le) (m := m) (M₀ := M₀) mM (c := c) hc (L := L) L1 (η := η) (θ := θ) (T := T) (ε := ε) T0 η0.le hη (ρ := √(min ((E - energy f (n₀.erase k)) / (f k * N k)) 1)) ρa (δ := (‖h‖ + 2 * ‖g‖) / (f k * N k * √σ)) d0 near (G := |‖g‖|) (le_abs_self _)
  obtain ⟨J, i, χ, w, H⟩ := step2 θ0 hδ e1 e2 e3 e4
  exact ⟨m, _, q, J, i, χ, w, m1, mM, ρ0, ρ1, q1, H⟩

/-- **The same for a quantity that can be measured.** This is `moves_state` for a quantity `B` of the matter that is its own reverse and at most one in size: what `B` shows changes from the time zero to the time `t` by at least `c₀ |sin (m f₀ t / 2)| - ε`. -/
theorem moves [FiniteDimensional ℂ W] {f₀ σ : ℝ} (f0 : 0 < f₀) (no : ¬ Alone h g) (s0 : 0 < σ) (s1 : σ ≤ 1) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ : ℕ, ∀ {T ε : ℝ}, 0 ≤ T → 0 < ε → ∃ N₁ : ℕ,
    ∀ {κ : Type*} [Countable κ] [DecidableEq κ] {f : κ → ℝ} {k : κ} {N : κ → ℕ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {Φ : Field κ W} {n₀ : κ →₀ ℕ} {E : ℝ},
      f k = f₀ → N₁ ≤ N k → (∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) → Evolves (law f R) U (fun _ => glow (fun _ => g) N {k}) → ‖Φ‖ = 1 → (∀ t, U t Φ = turn (-E * t) • Φ) → (∀ n, Φ n ≠ 0 → ∀ i, i ≠ k → n i = n₀ i) → f₀ * (σ * N k) ≤ E - energy f (n₀.erase k) →
      ∃ (m : ℕ) (ρ : ℝ) (B : W →L[ℂ] W) (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), 1 ≤ m ∧ m ≤ M₀ ∧ √σ ≤ ρ ∧ ρ ≤ 1 ∧ adjoint B = B ∧ ‖B‖ ≤ 1 ∧ Updown f k R g B N U Φ T c₀ ε ρ m χ w := by
  obtain ⟨c₀, c0, M₀, all⟩ := moves_state (h := h) (g := g) f0 no s0 s1
  refine ⟨c₀, c0, M₀, fun {T ε} T0 e0 => ?_⟩
  obtain ⟨N₁, all⟩ := all T0 e0
  refine ⟨N₁, fun {κ} _ _ {f k N R U Φ n₀ E} fk big hh hU one rest fixed hE => ?_⟩
  obtain ⟨m, ρ, q, J, i, χ, w, m1, mM, ρ0, ρ1, q1, H⟩ := all fk big hh hU one rest fixed hE
  exact ⟨m, ρ, ask q, J, i, χ, w, m1, mM, ρ0, ρ1, ask_sym q, ask_small q1.le, H⟩

/-- **The same without any condition on the other waves.** Now the waves other than `k` need not have fixed numbers of quanta in the state `Φ`, and `Φ` need not have the length one. `Φ` never changes and has the energy `E`. It is the sum of its parts `part k r Φ`, one for each pattern `r` of quanta of the other waves (`Eachpart`). Take a part that is not zero, and in which the energy left for the matter and the wave `k` is at least the share `σ` of the energy of `N k` quanta. Divide it by its length. Then it is a mixture of histories in which the chance of a state `q` of the matter changes, exactly as in `moves_state`. The numbers `c₀` and `M₀` are the same for all parts. The whole number `m`, the strength `ρ`, the state `q` and the histories may differ from part to part. -/
theorem moves_any [FiniteDimensional ℂ W] {f₀ σ : ℝ} (f0 : 0 < f₀) (no : ¬ Alone h g) (s0 : 0 < σ) (s1 : σ ≤ 1) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ : ℕ, ∀ {T ε : ℝ}, 0 ≤ T → 0 < ε → ∃ N₁ : ℕ,
    ∀ {κ : Type*} [Countable κ] [DecidableEq κ] {f : κ → ℝ} {k : κ} {N : κ → ℕ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {Φ : Field κ W} {E : ℝ},
      f k = f₀ → N₁ ≤ N k → (∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) → Evolves (law f R) U (fun _ => glow (fun _ => g) N {k}) → (∀ t, U t Φ = turn (-E * t) • Φ) → ∀ r : κ →₀ ℕ, part k r Φ ≠ 0 → f₀ * (σ * N k) ≤ E - energy f r →
      ∃ (m : ℕ) (ρ : ℝ) (q : W) (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), 1 ≤ m ∧ m ≤ M₀ ∧ √σ ≤ ρ ∧ ρ ≤ 1 ∧ ‖q‖ = 1 ∧ Updown f k R g (ask q) N U (((‖part k r Φ‖⁻¹ : ℝ) : ℂ) • part k r Φ) T c₀ ε ρ m χ w := by
  obtain ⟨c₀, c0, M₀, all⟩ := moves_state (h := h) (g := g) f0 no s0 s1
  refine ⟨c₀, c0, M₀, fun {T ε} T0 e0 => ?_⟩
  obtain ⟨N₁, all⟩ := all T0 e0
  refine ⟨N₁, fun {κ} _ _ {f k N R U Φ E} fk big hh hU rest r ne hE => ?_⟩
  have one := unit_of ne
  have rest' := part_rests hU rest r ((‖part k r Φ‖⁻¹ : ℝ) : ℂ)
  have fixed : ∀ n, (((‖part k r Φ‖⁻¹ : ℝ) : ℂ) • part k r Φ) n ≠ 0 → ∀ i, i ≠ k → n i = r i := fun n hn => part_fixed n hn
  have hE' : f₀ * (σ * N k) ≤ E - energy f (r.erase k) := by rw [part_pattern ne]; exact hE
  exact all fk big hh hU one rest' fixed hE'

#print axioms sharp_energy
#print axioms balance
#print axioms steps
#print axioms ladder
#print axioms tie
#print axioms tie_back
#print axioms tie_norm
#print axioms force_small
#print axioms strength_at
#print axioms sharp_strength
#print axioms tied_state
#print axioms tied
#print axioms moves_state
#print axioms moves
#print axioms moves_any
end Mattermoves
