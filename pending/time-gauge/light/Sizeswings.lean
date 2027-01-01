import Sizepaths

/- **The size of a closed universe changes along the course of the light.** The whole energy is zero and the state of the whole does not change. The size has two neighbouring levels `i` and `i + 1`, and it acts on an atom with two levels. The light acts on the atom only. The quantity is the squared size `Populated.square`. The states of size and atom that are found along the course of the light have different mean values of the squared size, and the change is at least a fixed part of the squared size itself (`size_changes`). -/
namespace Sizeswings
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace
open Waveclocks (Field beside)
open Portrait (area)
open Lawstands (Two)
open Movedatom (upper)
open Inquanta (flip)
open Asklight (seen)
open Lightclock (turned)
open Inlight (Evolves)
open Populated (sizes grow stay square)
open Friedmann (link link_ge link_le)
open Anymatter (floor floors)
open Strongstate (later)
open Pairsums Weaklight Timeandchange Sizewindow Windowlaw Windowtime Windowapart Lightpaths Mustswing Sizepaths

universe u

section square
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem mean_add (A B : W →L[ℂ] W) (v : W) : mean (A + B) v = mean A v + mean B v := by
  rw [mean, add_apply, inner_add_right, Complex.add_re, mean, mean]

theorem mean_star [CompleteSpace W] (A : W →L[ℂ] W) (v : W) : mean (adjoint A) v = mean A v := by
  rw [mean, adjoint_inner_right, ← inner_conj_symm, Complex.conj_re, mean]

theorem swing_small (v : Win 1 W) : |mean (swing W) v| ≤ ‖v‖ ^ 2 := by
  rw [swing_mean, abs_mul, abs_two, win_norm, Fin.sum_univ_two]
  have := (Complex.abs_re_le_norm ⟪v 0, v 1⟫_ℂ).trans (norm_inner_le_norm _ _)
  nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖)]

variable [CompleteSpace W]

/-- **The mean value of the squared size in the window.** The window has the levels `i` and `i + 1`, and `K` is so large that these levels are not cut off. The last term is the only one that can move much. -/
theorem square_mean {i K : ℕ} (iK : i + 2 ≤ K) (v : Win 1 W) : mean (square K) (into i v) = (2 * i + 3 / 2) * ‖v‖ ^ 2 + 2 * ‖v 1‖ ^ 2 + link i * mean (swing W) v := by
  have F := floors (fun _ => LinearIsometryEquiv.refl ℂ W) K
  have n1 : i ≠ i + 1 := by omega
  have n2 : i + 1 ≠ i := by omega
  have n3 : i ≠ i + 1 + 1 := by omega
  have n4 : i + 1 ≠ i + 1 + 1 := by omega
  have iv : into i v = floor i (v 0) + floor (i + 1) (v 1) := by
    rw [into_at, Fin.sum_univ_two]
    rfl
  have a : mean (grow K) (into i v) = link i * (⟪v 0, v 1⟫_ℂ).re := by
    rw [mean, iv, map_add, F.grows i (by omega), F.grows (i + 1) (by omega)]
    simp only [inner_add_left, inner_add_right, inner_smul_right, F.apart]
    have k : (⟪v 1, v 0⟫_ℂ).re = (⟪v 0, v 1⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
    rw [if_neg n1, if_neg n3, if_neg n4]
    simp [k]
  have b : mean (stay K) (into i v) = (2 * i + 3 / 2) * ‖v 0‖ ^ 2 + (2 * (i + 1) + 3 / 2) * ‖v 1‖ ^ 2 := by
    rw [mean, iv, map_add, F.stays i (by omega), F.stays (i + 1) (by omega)]
    simp only [inner_add_left, inner_add_right, inner_smul_right, F.apart]
    rw [if_neg n1, if_neg n2, if_pos trivial, if_pos trivial, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    simp only [add_zero, zero_add, Complex.add_re, Complex.re_ofReal_mul, Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]
    push_cast
    ring
  rw [square, mean_add, mean_add, mean_star, a, b, swing_mean, win_norm, Fin.sum_univ_two]
  ring

/-- **The squared size is about `2 i`.** Its mean value in the window lies between `i` and `5 (i + 1)`, for a state of length one. -/
theorem square_between {i K : ℕ} (iK : i + 2 ≤ K) (v : Win 1 W) : i * ‖v‖ ^ 2 ≤ mean (square K) (into i v) ∧ mean (square K) (into i v) ≤ 5 * (i + 1) * ‖v‖ ^ 2 := by
  rw [square_mean iK]
  have a := abs_le.mp (swing_small v)
  have n := sq_nonneg ‖v‖
  have o : ‖v 1‖ ^ 2 ≤ ‖v‖ ^ 2 := by rw [win_norm, Fin.sum_univ_two]; linarith [sq_nonneg ‖v 0‖]
  have o' := sq_nonneg ‖v 1‖
  have l0 : 0 ≤ link i := le_trans (by positivity) (link_ge i)
  have l1 := mul_le_mul_of_nonneg_right (link_le i) n
  have b1 := mul_le_mul_of_nonneg_left a.1 l0
  have b2 := mul_le_mul_of_nonneg_left a.2 l0
  have i0 : (0 : ℝ) ≤ i * ‖v‖ ^ 2 := by positivity
  constructor <;> nlinarith

/-- The squared size, seen in the window. -/
noncomputable def small (i : ℕ) : Win 1 W →L[ℂ] Win 1 W := adjoint (into i) ∘L square (i + 2) ∘L into i

theorem small_mean {i K : ℕ} (iK : i + 2 ≤ K) (v : Win 1 W) : mean (square K) (into i v) = mean (small i) v := by
  rw [square_mean iK, ← square_mean le_rfl, mean, mean, small, comp_apply, comp_apply, adjoint_inner_right]

theorem square_norm (i : ℕ) : ‖square (Q := W) (i + 2)‖ ≤ 14 * (i + 1) := by
  have F := floors (fun _ => LinearIsometryEquiv.refl ℂ W) (i + 2)
  have g' : ‖adjoint (grow (Q := W) (i + 2))‖ ≤ ((i + 2 : ℕ) : ℝ) + 2 := by rw [LinearIsometryEquiv.norm_map]; exact F.normA
  have k := (norm_add_le (stay (Q := W) (i + 2)) (grow (i + 2) + adjoint (grow (Q := W) (i + 2)))).trans (add_le_add F.normD ((norm_add_le _ _).trans (add_le_add F.normA g')))
  rw [square]
  push_cast at k
  linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

theorem small_norm (i : ℕ) : ‖small (W := W) i‖ ≤ 14 * (i + 1) := opNorm_le_bound _ (by positivity) fun v => by
  have a := (square (Q := W) (i + 2)).le_of_opNorm_le (square_norm i) (into i v)
  rw [into_norm] at a
  refine le_trans ?_ a
  have b : ‖small i v‖ ^ 2 ≤ ‖small i v‖ * ‖square (i + 2) (into i v)‖ := by
    have k := norm_inner_le_norm (𝕜 := ℂ) (into i (small i v)) (square (i + 2) (into i v))
    have e : ⟪into i (small i v), square (i + 2) (into i v)⟫_ℂ = ⟪small i v, small i v⟫_ℂ := by rw [← adjoint_inner_right]; rfl
    rw [e, inner_self_eq_norm_sq_to_K, into_norm, norm_pow, RCLike.norm_ofReal, abs_norm] at k
    exact k
  rcases (norm_nonneg (small i v)).eq_or_lt with z | p
  · rw [← z]; exact norm_nonneg _
  · rw [sq] at b
    exact le_of_mul_le_mul_left b p

/-- If the overlap of the two levels changes and the state keeps its length, then the squared size changes. -/
theorem small_moves (i : ℕ) {v w : Win 1 W} (same : ‖v‖ = ‖w‖) : (i + 1) * |mean (swing W) v - mean (swing W) w| ≤ |mean (small i) v - mean (small i) w| + 2 * ‖w‖ ^ 2 := by
  rw [← small_mean le_rfl, ← small_mean le_rfl, square_mean le_rfl, square_mean le_rfl, same]
  have o : ∀ v : Win 1 W, ‖v 1‖ ^ 2 ≤ ‖v‖ ^ 2 := fun v => by rw [win_norm, Fin.sum_univ_two]; linarith [sq_nonneg ‖v 0‖]
  have h1 := o v
  rw [same] at h1
  have h2 := o w
  have k : |‖v 1‖ ^ 2 - ‖w 1‖ ^ 2| ≤ ‖w‖ ^ 2 := abs_le.mpr ⟨by linarith [sq_nonneg ‖v 1‖], by linarith [sq_nonneg ‖w 1‖]⟩
  have l := mul_le_mul_of_nonneg_right (link_ge i) (abs_nonneg (mean (swing W) v - mean (swing W) w))
  have l0 : 0 ≤ link i := le_trans (by positivity) (link_ge i)
  have e : link i * (mean (swing W) v - mean (swing W) w) = ((2 * i + 3 / 2) * ‖w‖ ^ 2 + 2 * ‖v 1‖ ^ 2 + link i * mean (swing W) v - ((2 * i + 3 / 2) * ‖w‖ ^ 2 + 2 * ‖w 1‖ ^ 2 + link i * mean (swing W) w)) - 2 * (‖v 1‖ ^ 2 - ‖w 1‖ ^ 2) := by ring
  rw [← abs_of_nonneg l0, ← abs_mul, e] at l
  refine l.trans ((abs_sub _ _).trans ?_)
  rw [abs_mul, abs_two]
  linarith

end square

variable {κ : Type u} [Fintype κ] [DecidableEq κ] {f : κ → ℝ}

/-- **From the overlap to the squared size, for the states that are found.** `V z` is the law up to the time `u` in the light that begins at `z`. The laws change the overlap of the two levels by more than `y` on the average. The level `i` is large, and the error `s` of Schrödinger's equation is small. Then the squared size in the states that are found along the course of the light changes by more than `y (i + 1) / 4`. -/
theorem square_moves {Φ : (κ →₀ ℕ) → Win 1 Two} (one : HasSum (fun n => ‖Φ n‖ ^ 2) 1) {V : (κ → ℂ) → Win 1 Two ≃ₗᵢ[ℂ] Win 1 Two} {E u y : ℝ} {i : ℕ} (y0 : 0 < y) (large : 4 ≤ y * (i + 1)) {b : (κ → ℂ) → ℝ} (ib : Integrable b (area κ)) (ae : ∀ᵐ z ∂(area κ), ‖OneTime.turn (-E * u) • seen Φ (turned f u z) - V z (seen Φ z)‖ ^ 2 ≤ b z) (le : ∫ z, b z ∂(area κ) ≤ (y / 112) ^ 2)
    (mV : AEStronglyMeasurable (fun z => V z (seen Φ z)) (area κ)) (moves : y < ∫ z, |mean (swing Two) (V z (seen Φ z)) - mean (swing Two) (seen Φ z)| ∂(area κ)) :
    y * (i + 1) / 4 < ∫ z, |mean (small i) (seen Φ (turned f u z)) - mean (small i) (seen Φ z)| ∂(area κ) := by
  have mx := Reallight.seen_meas one.summable
  have sq : Integrable (fun z => ‖seen Φ z‖ ^ 2) (area κ) := (Asklight.seen_norm one.summable).1.integrable_norm_pow two_ne_zero
  have sq1 : ∫ z, ‖seen Φ z‖ ^ 2 ∂(area κ) = 1 := (Asklight.seen_norm one.summable).2.trans one.tsum_eq
  have i0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have int : ∀ O : Win 1 Two →L[ℂ] Win 1 Two, Integrable (fun z => |mean O (V z (seen Φ z)) - mean O (seen Φ z)|) (area κ) := fun O =>
    (sq.const_mul (2 * ‖O‖)).mono' (((mean_cont O).comp_aestronglyMeasurable mV).sub ((mean_cont O).comp_stronglyMeasurable mx).aestronglyMeasurable).norm (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_abs]
      have a := mean_small O (V z (seen Φ z))
      rw [LinearIsometryEquiv.norm_map] at a
      have := abs_sub (mean O (V z (seen Φ z))) (mean O (seen Φ z))
      linarith [mean_small O (seen Φ z)])
  have total := integral_mono ((int (swing Two)).const_mul ((i : ℝ) + 1)) ((int (small i)).add (sq.const_mul 2)) fun z => small_moves i (LinearIsometryEquiv.norm_map (V z) (seen Φ z))
  have split : ∫ z, (|mean (small i) (V z (seen Φ z)) - mean (small i) (seen Φ z)| + 2 * ‖seen Φ z‖ ^ 2) ∂(area κ) = ∫ z, |mean (small i) (V z (seen Φ z)) - mean (small i) (seen Φ z)| ∂(area κ) + 2 := by
    rw [integral_add (int _) (sq.const_mul 2), integral_const_mul, sq1, mul_one]
  rw [integral_const_mul] at total
  have t := total.trans_eq split
  have g := mul_lt_mul_of_pos_left moves i0
  have step : y * (i + 1) / 2 < ∫ z, |mean (small i) (V z (seen Φ z)) - mean (small i) (seen Φ z)| ∂(area κ) := by linarith
  have norm := small_norm (W := Two) i
  have k := found_swing one (s := y / 112) (by positivity) ib ae le (by
    have := mul_le_mul_of_nonneg_right norm (by positivity : 0 ≤ y / 112)
    linarith) step
  linarith

/-- A strength that makes the level of the size large. -/
theorem level_large {c y : ℝ} (c0 : 0 < c) (y0 : 0 < y) : ∃ l₂ : ℝ, 0 < l₂ ∧ ∀ l, 0 < l → l ≤ l₂ → 4 ≤ y * (c / l ^ 2) := by
  refine ⟨√(c * y / 4), Real.sqrt_pos.mpr (by positivity), fun l l0 le => ?_⟩
  have := pow_le_pow_left₀ l0.le le 2
  rw [Real.sq_sqrt (by positivity)] at this
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

/-- **One solution in the window.** If the laws in the light change the overlap of the two levels by more than `y`, and the error is small, then the squared size in the states that are found changes by more than `y (i + 1) / 4`, wherever the window is put, if only the level `i` is large. -/
theorem window_part {Q : ℝ → Win 1 Two ≃ₗᵢ[ℂ] Win 1 Two} (contQ : ∀ w, Continuous fun t => Q t w) (startQ : ∀ w, Q 0 w = w) {D : Win 1 Two →L[ℂ] Win 1 Two} (sym : adjoint D = D) {r : κ → ℝ} {E g y T : ℝ} {Φ : (κ →₀ ℕ) → Win 1 Two} (one : HasSum (fun n => ‖Φ n‖ ^ 2) 1) (true_ : Lightclock.Timeless f Q (fun k => (r k : ℂ) • D) E Φ) (g0 : 0 ≤ g) (hg : ∑ k, ‖(r k : ℂ) • D‖ ^ 2 ≤ g ^ 2) (y0 : 0 < y) (less : g * T ≤ y / 112)
    (swings : ∀ V : (κ → ℂ) → ℝ → Win 1 Two ≃ₗᵢ[ℂ] Win 1 Two, (∀ z, Evolves Q (V z) fun t => Lightforce.field r (turned f t z) • D) → ∃ u, 0 ≤ u ∧ u ≤ T ∧ y < ∫ z, |mean (swing Two) (V z u (seen Φ z)) - mean (swing Two) (seen Φ z)| ∂(area κ)) :
    ∃ u, 0 ≤ u ∧ u ≤ T ∧ ∀ i : ℕ, 4 ≤ y * (i + 1) → y * (i + 1) / 4 < ∫ z, |mean (small i) (seen Φ (turned f u z)) - mean (small i) (seen Φ z)| ∂(area κ) := by
  obtain ⟨V, hV, near⟩ := Lighttime.light_time contQ startQ one true_ hg
  simp only [Reallight.push_field sym] at hV
  obtain ⟨u, u0, uT, go⟩ := swings V hV
  obtain ⟨b, ib, ae, bound⟩ := near u u0
  refine ⟨u, u0, uT, fun i large => ?_⟩
  have s : g * u ≤ y / 112 := (mul_le_mul_of_nonneg_left uT g0).trans less
  have mV : AEStronglyMeasurable (fun z => V z u (seen Φ z)) (area κ) := by
    obtain ⟨L, hL⟩ := laws contQ sym f
    have same : ∀ z, V z = L fun k => (r k : ℂ) * z k := fun z => Lawstands.one_law (hV z) (by simpa only [wave_field] using hL _)
    simp only [same]
    have ca : Continuous fun z : κ → ℂ => fun k => (r k : ℂ) * z k := by fun_prop
    exact ((joint contQ startQ hL).comp_stronglyMeasurable ((ca.stronglyMeasurable.prodMk (Reallight.seen_meas one.summable)).prodMk stronglyMeasurable_const)).aestronglyMeasurable
  exact square_moves one y0 large ib ae (bound.trans (pow_le_pow_left₀ (mul_nonneg g0 u0) s 2)) mV go

/-- **The solutions in the window**, for all strengths `l` that are small enough. -/
theorem window_states [Nonempty κ] (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) {ω β : ℝ} (ω0 : ω ≠ 0) (β0 : β ≠ 0) {Q : ℝ → Win 1 Two ≃ₗᵢ[ℂ] Win 1 Two} (contQ : ∀ w, Continuous fun t => Q t w) (groupQ : ∀ s t w, Q (s + t) w = Q s (Q t w)) (hQ : ∀ w t, HasDerivAt (fun t => (Q t).symm w) (Complex.I • (Q t).symm (whole ((ω : ℂ) • upper) (mat ((β : ℂ) • hops 1) sign) w)) t) :
    ∃ y T y' T' c l₀ : ℝ, 0 < y ∧ 0 < T ∧ 0 < y' ∧ 0 < T' ∧ 0 < c ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (E : ℝ) (Φ : (κ →₀ ℕ) → Win 1 Two), 2 * (c / l ^ 2) ≤ E ∧ HasSum (fun n => ‖Φ n‖ ^ 2) 1 ∧ Lightclock.Timeless f Q (fun k => ((l * ρ k : ℝ) : ℂ) • mat 1 (flip 1)) E Φ ∧ ¬ Litbody.Hardly (area κ) (turned f) (seen Φ) T y ∧ 4 * (l * √(∑ k, (ρ k * ‖flip 1‖) ^ 2) * T) ≤ y ∧ 4 ≤ y' * (c / l ^ 2) ∧
      ∃ u, 0 ≤ u ∧ u ≤ T' ∧ ∀ i : ℕ, 4 ≤ y' * (i + 1) → y' * (i + 1) / 4 < ∫ z, |mean (small i) (seen Φ (turned f u z)) - mean (small i) (seen Φ z)| ∂(area κ) := by
  haveI : FiniteDimensional ℂ Two := Evenatom.two_fin
  haveI : Nontrivial Two := Evenchance.two_more
  haveI := win_more (C := 1) (W := Two)
  have startQ : ∀ w, Q 0 w = w := fun w => (Q 0).injective (by rw [← groupQ, add_zero])
  have symd : adjoint (mat (C := 1) 1 (flip 1)) = mat 1 (flip 1) := mat_sym Matrix.conjTranspose_one (Inquanta.flip_sym 1)
  obtain ⟨N, m, M, l₀, N0, m0, M0, l₀0, -, states⟩ := weak_light pos diff contQ groupQ hQ (mat 1 (flip 1)) ρ some (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  obtain ⟨y, T, g₀, y0, T0, g₀0, change⟩ := all_change pos diff groupQ hQ (self_energy contQ groupQ hQ) symd (atom_apart ω0 (hops_leave β) sign) ρ N0 m0 M0
  obtain ⟨y', T', y'0, T'0, swings⟩ := laws_swing (f := f) contQ startQ (Reallight.forward groupQ hQ) symd (size_unsteady pos ω0 β0) ρ N0 m0 M0
  have G0 : 0 ≤ √(∑ k, (ρ k * ‖flip 1‖) ^ 2) := Real.sqrt_nonneg _
  have card : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have c0 : (0 : ℝ) < 1 / (256 * Fintype.card κ) := by positivity
  obtain ⟨l₁, l₁0, weak⟩ := weak_enough y0 T0 g₀0 G0 l₀0
  obtain ⟨l₂, l₂0, weak'⟩ := weak_enough (y := y' / 28) (by positivity) T'0 g₀0 G0 l₀0
  obtain ⟨l₃, l₃0, large⟩ := level_large c0 y'0
  refine ⟨y, T, y', T', _, min l₁ (min l₂ l₃), y0, T0, y'0, T'0, c0, lt_min l₁0 (lt_min l₂0 l₃0), fun l l0 le => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := weak l l0 (le.trans (min_le_left _ _))
  obtain ⟨-, -, -, e5⟩ := weak' l l0 (le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e6 := large l l0 (le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨E, Φ, lowE, -, -, true_, -, st⟩ := states l l0 e1
  have less := (mul_le_mul_of_nonneg_left (sums_mono ρ (opNorm_nonneg _) (mat_one_le (C := 1) (flip 1))) l0.le).trans e3
  refine ⟨E, Φ, le_trans (le_of_eq ?_) lowE, st.one, true_, change l l0 e2 less E Φ true_ st, e4, e6, ?_⟩
  · field_simp
    norm_num
  · exact window_part contQ startQ symd st.one true_ (mul_nonneg l0.le G0) (single_le l ρ (mat_one_le (C := 1) (flip 1))) y'0 (by linarith) fun V hV => swings l Φ st V hV

/-- **The size of a closed universe changes along the course of the light, and it acts on the matter and the matter on it.**

There are finitely many waves with positive and pairwise different frequencies. The atom has two levels that are `ω` apart, with `ω` not zero, and the light acts on its dipole only. The size has the two levels `i` and `i + 1`. The energy between size and atom is `β` times the step of the size with the sign of the atom, with `β` not zero. Then there are numbers that do not depend on the strength `l` of single quanta, so that for every small enough `l` there is a closed universe:

* `Ψ` solves "energy times state = zero", so the state of the whole does not change (`Shown.timeless`).
* The light shows a time for size and atom together. They follow Schrödinger's equation, with an error that goes to zero with `l`, and they are changed (`Shown.time`).
* The level `i` is at least `c / l ^ 2 - 1`, so the universe is large.
* At some time `u` up to `T'` the mean value of the squared size in the states that are found along the course of the light differs from the first one by more than `y' (i + 1)`, on the average over all lights. The squared size itself lies between `i` and `5 (i + 1)` (`square_between`). So it changes by a fixed part of itself. -/
theorem size_changes [Nonempty κ] (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (ρ : κ → ℝ) (some : ∃ k, ρ k ≠ 0) {ω β : ℝ} (ω0 : ω ≠ 0) (β0 : β ≠ 0) :
    ∃ R : ℝ → Two ≃ₗᵢ[ℂ] Two, (∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (((ω : ℂ) • upper) w)) t) ∧ ∃ y T G y' T' c l₀ : ℝ, 0 < y ∧ 0 < T ∧ 0 ≤ G ∧ 0 < y' ∧ 0 < T' ∧ 0 < c ∧ 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (i : ℕ) (e : ℝ) (P : ℝ → Field Unit Two ≃ₗᵢ[ℂ] Field Unit Two) (Ψ : (κ →₀ ℕ) → Field Unit Two),
      |e| ≤ 1 ∧ c / l ^ 2 ≤ i + 1 ∧ Evolves (sizes (later e R)) P (fun _ => moved i (mat ((β : ℂ) • hops 1) sign)) ∧ (∀ n, ∃ v : Win 1 Two, Ψ n = into i v) ∧ Shown f P (beside (flip 1)) (fun k => l * ρ k) 0 Ψ (l * G) T y ∧
      ∃ u, 0 ≤ u ∧ u ≤ T' ∧ ∀ K, i + 2 ≤ K → y' * (i + 1) < ∫ z, |mean (square K) (seen Ψ (turned f u z)) - mean (square K) (seen Ψ z)| ∂(area κ) := by
  have selfh : adjoint ((ω : ℂ) • upper) = (ω : ℂ) • upper := by rw [LinearIsometryEquiv.map_smulₛₗ, Inquanta.upper_sym, Complex.conj_ofReal]
  obtain ⟨R, cont, group, hh⟩ := Atomintime.has_law selfh
  have symB : adjoint (mat ((β : ℂ) • hops 1) sign) = mat ((β : ℂ) • hops 1) sign := mat_sym (hops_star β) sign_sym
  obtain ⟨Q, contQ, groupQ, hQ⟩ := Atomintime.has_law (whole_sym selfh symB)
  obtain ⟨y, T, y', T', c, l₀, y0, T0, y'0, T'0, c0, l₀0, states⟩ := window_states pos diff ρ some ω0 β0 contQ groupQ hQ
  refine ⟨R, hh, y / 2, T, √(∑ k, (ρ k * ‖flip 1‖) ^ 2), y' / 4, T', c, l₀, by positivity, T0, Real.sqrt_nonneg _, by positivity, T'0, c0, l₀0, fun l l0 le => ?_⟩
  obtain ⟨E, Φ, lowE, one, true_, moves, less, large, u, u0, uT, go⟩ := states l l0 le
  have E0 : 0 ≤ E := le_trans (by positivity) lowE
  obtain ⟨i, e, P, fits, near, hP, contP, startP, -, put⟩ := whole_place (κ := κ) (f := f) cont group hh symB groupQ hQ E0
  have high : c / l ^ 2 ≤ i + 1 := by linarith [(abs_le.mp near).1]
  have sym' : adjoint (beside (κ := Unit) (flip 1)) = beside (flip 1) := by rw [Atomlight.beside_star, Inquanta.flip_sym]
  refine ⟨i, e, P, fun n => into i (Φ n), near, high, hP, fun n => ⟨Φ n, rfl⟩, shown contP startP sym' (by simpa only [into_norm] using one) (put _ _ Φ true_) (mul_nonneg l0.le (Real.sqrt_nonneg _)) (single_le l ρ (Atomlight.beside_norm (flip 1))) y0 (fun still => moves (still_into one.summable i still)) less, u, u0, uT, fun K iK => ?_⟩
  have k := go i (large.trans (mul_le_mul_of_nonneg_left high y'0.le))
  simp only [seen_into one.summable, small_mean iK]
  linarith

#print axioms mean_add
#print axioms mean_star
#print axioms swing_small
#print axioms square_mean
#print axioms square_between
#print axioms small_mean
#print axioms square_norm
#print axioms small_norm
#print axioms small_moves
#print axioms square_moves
#print axioms level_large
#print axioms window_part
#print axioms window_states
#print axioms size_changes
end Sizeswings
