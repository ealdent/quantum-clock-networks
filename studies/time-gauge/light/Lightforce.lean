import Pairsums
import Lightclock

/- **How strong the light is that is found.** `Φ` is any solution of the equation without time (`Lightclock.Timeless`) in which every power of the number of quanta has a finite mean. The frequencies of the waves are pairwise different. If one asks for the amplitudes `z` of all waves, the field that a body feels is `field r z`, where `r k` are its couplings. **The mean square of this field is the sum of `2 * r k ^ 2 * (mean number of quanta in the wave k + 1)`, up to an error that grows only like the root of the number of quanta** (`field_mean`). So the waves act as if their phases were independent of each other, and for many quanta the field is strong. The proof uses that nothing changes in a solution: the overlap of two parts of `Φ` times the difference of their energies is what the interaction does (`swing`). -/
namespace Lightforce
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
open OneTime (turn turn_norm)
open Waveclocks (energy energy_add energy_one)
open Portrait (area)
open Askall (amp amp_apart)
open Asklight (acts push seen seen_sum raise_one raised not_raised amp_more)
open Lightclock (Timeless)
open Rowsum (row_norm row_overlap)
open Pairsums

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {A : κ → W →L[ℂ] W} {E : ℝ} {Φ : (κ →₀ ℕ) → W}

omit [DecidableEq κ] in
/-- **Two parts of a solution.** The difference of the energies of the light in two patterns, times the overlap of the two parts of the state, is what the interaction does. The energy of the matter has dropped out. -/
theorem swing (h : Timeless f R A E Φ) (n m : κ →₀ ℕ) : ((energy f m - energy f n : ℝ) : ℂ) * ⟪Φ n, Φ m⟫_ℂ = ⟪acts A Φ n, Φ m⟫_ℂ - ⟪Φ n, acts A Φ m⟫_ℂ := by
  have t0 : ∀ a : ℝ, turn (a * 0) = 1 := fun a => by simp [turn]
  have d := (h n 0).inner ℂ (h m 0)
  have e : ∀ s : ℝ, ⟪turn ((energy f n - E) * s) • (R s).symm (Φ n), turn ((energy f m - E) * s) • (R s).symm (Φ m)⟫_ℂ = turn ((energy f m - energy f n) * s) * ⟪Φ n, Φ m⟫_ℂ := fun s => by
    rw [inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map, ← mul_assoc, Anyroom.turn_conj, ← OneTime.turn_add]
    congr 2
    ring
  simp only [e, t0, one_smul, inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map] at d
  have k := d.unique ((Anyroom.turn_moves (energy f m - energy f n) 0).mul_const ⟪Φ n, Φ m⟫_ℂ)
  rw [t0, mul_one, map_neg, Complex.conj_I] at k
  have i : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination Complex.I * k + (((energy f m - energy f n : ℝ) : ℂ) * ⟪Φ n, Φ m⟫_ℂ - ⟪acts A Φ n, Φ m⟫_ℂ + ⟪Φ n, acts A Φ m⟫_ℂ) * i

omit [Fintype κ] [DecidableEq κ] in
theorem energy_more (f : κ → ℝ) (n : κ →₀ ℕ) (k : κ) : energy f (n + Finsupp.single k 1) = energy f n + f k := by rw [energy_add, energy_one, Nat.cast_one, one_mul]

omit [Fintype κ] [DecidableEq κ] [CompleteSpace W] in
theorem inner_roots (a b : ℕ) (x y : W) : ⟪(√(a : ℝ) : ℂ) • x, (√(b : ℝ) : ℂ) • y⟫_ℂ = (√(a : ℝ) : ℂ) * (√(b : ℝ) : ℂ) * ⟪x, y⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, mul_assoc]

/-- Two quanta taken out: what the interaction does. -/
theorem twice (tame : Tame Φ) (h : Timeless f R A E Φ) (k l : κ) : ((f k + f l : ℝ) : ℂ) * pair Φ (down k (down l Φ)) = pair (acts A Φ) (down k (down l Φ)) - pair Φ (down k (down l (acts A Φ))) := by
  have V := acts_tame A tame
  rw [pair, pair, pair, ← (pair_adds V.sq ((tame.down l).down k).sq).tsum_sub (pair_adds tame.sq ((V.down l).down k).sq), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have s := swing h n (n + Finsupp.single k 1 + Finsupp.single l 1)
  rw [energy_more, energy_more] at s
  simp only [down_at, inner_smul_right]
  linear_combination (√((n k + 1 : ℕ) : ℝ) : ℂ) * (√(((n + Finsupp.single k 1 : κ →₀ ℕ) l + 1 : ℕ) : ℝ) : ℂ) * s + (√((n k + 1 : ℕ) : ℝ) : ℂ) * (√(((n + Finsupp.single k 1 : κ →₀ ℕ) l + 1 : ℕ) : ℝ) : ℂ) * ⟪Φ n, Φ (n + Finsupp.single k 1 + Finsupp.single l 1)⟫_ℂ * (by push_cast; ring : ((f k + f l : ℝ) : ℂ) = ((energy f n + f k + f l - energy f n : ℝ) : ℂ))

/-- One quantum taken out of each of two waves: what the interaction does. -/
theorem across (tame : Tame Φ) (h : Timeless f R A E Φ) (k l : κ) : ((f l - f k : ℝ) : ℂ) * pair (down k Φ) (down l Φ) = pair (down k (acts A Φ)) (down l Φ) - pair (down k Φ) (down l (acts A Φ)) := by
  have V := acts_tame A tame
  rw [pair, pair, pair, ← (pair_adds (V.down k).sq (tame.down l).sq).tsum_sub (pair_adds (tame.down k).sq (V.down l).sq), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have s := swing h (n + Finsupp.single k 1) (n + Finsupp.single l 1)
  rw [energy_more, energy_more] at s
  simp only [down_at, inner_roots]
  linear_combination (√((n k + 1 : ℕ) : ℝ) : ℂ) * (√((n l + 1 : ℕ) : ℝ) : ℂ) * s + (√((n k + 1 : ℕ) : ℝ) : ℂ) * (√((n l + 1 : ℕ) : ℝ) : ℂ) * ⟪Φ (n + Finsupp.single k 1), Φ (n + Finsupp.single l 1)⟫_ℂ * (by push_cast; ring : ((f l - f k : ℝ) : ℂ) = ((energy f n + f l - (energy f n + f k) : ℝ) : ℂ))

omit [Fintype κ] [CompleteSpace W] in
theorem pair_if {u v : (κ →₀ ℕ) → W} (k l : κ) : pair u (if k = l then v else 0) = if k = l then pair u v else 0 := by
  split_ifs
  · rfl
  · exact pair_zero u

/-- **The interaction does little here.** Nearly everything cancels, and one quantum is left. -/
theorem twice_left (tame : Tame Φ) (k l : κ) : pair (acts A Φ) (down k (down l Φ)) - pair Φ (down k (down l (acts A Φ))) = -(pair Φ (down l (on (A k) Φ)) + pair Φ (down k (on (A l) Φ))) := by
  have dd := (tame.down l).down k
  have a := fun j => tame.on (A j)
  have b := fun j => tame.on (adjoint (A j))
  have each : ∀ j, pair (up j (on (A j) Φ) + down j (on (adjoint (A j)) Φ)) (down k (down l Φ)) - pair Φ (down k (down l (up j (on (A j) Φ) + down j (on (adjoint (A j)) Φ)))) = -((if k = j then pair Φ (down l (on (A j) Φ)) else 0) + if l = j then pair Φ (down k (on (A j) Φ)) else 0) := fun j => by
    rw [pair_add' dd ((a j).up j) ((b j).down j), map_add, map_add, pair_add tame ((((a j).up j).down l).down k) ((((b j).down j).down l).down k)]
    have one : pair (up j (on (A j) Φ)) (down k (down l Φ)) = pair Φ (down k (down l (down j (on (adjoint (A j)) Φ)))) := by
      have := pair_on (adjoint (A j)) Φ (down j (down k (down l Φ)))
      rw [adjoint_adjoint] at this
      rw [pair_move, this, down_on, down_on, down_on, down_down j k, down_down j l]
    have two : pair (down j (on (adjoint (A j)) Φ)) (down k (down l Φ)) = pair Φ (up j (down k (down l (on (A j) Φ)))) := by
      rw [← pair_move', pair_on, down_on, down_on, up_on]
    have three : down k (down l (up j (on (A j) Φ))) = up j (down k (down l (on (A j) Φ))) + ((if k = j then down l (on (A j) Φ) else 0) + if l = j then down k (on (A j) Φ) else 0) := by
      rw [down_up, map_add, down_up, add_assoc]
      congr 2
      split_ifs
      · rfl
      · exact map_zero _
    have t1 : Tame (if k = j then down l (on (A j) Φ) else 0) := by split_ifs; exacts [(a j).down l, tame_zero]
    have t2 : Tame (if l = j then down k (on (A j) Φ) else 0) := by split_ifs; exacts [(a j).down k, tame_zero]
    rw [one, two, three, pair_add tame ((((a j).down l).down k).up j) (t1.add t2), pair_add tame t1 t2, pair_if, pair_if]
    ring
  rw [acts_parts, pair_sum' _ dd fun j => ((a j).up j).add ((b j).down j), map_sum, map_sum, pair_sum _ tame fun j => ((((a j).up j).add ((b j).down j)).down l).down k, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => each j, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]

theorem across_left (tame : Tame Φ) (k l : κ) : pair (down k (acts A Φ)) (down l Φ) - pair (down k Φ) (down l (acts A Φ)) = pair (on (A k) Φ) (down l Φ) - pair (down k Φ) (on (A l) Φ) := by
  have dk := tame.down k
  have dl := tame.down l
  have a := fun j => tame.on (A j)
  have b := fun j => tame.on (adjoint (A j))
  have each : ∀ j, pair (down k (up j (on (A j) Φ) + down j (on (adjoint (A j)) Φ))) (down l Φ) - pair (down k Φ) (down l (up j (on (A j) Φ) + down j (on (adjoint (A j)) Φ))) = (if k = j then pair (on (A j) Φ) (down l Φ) else 0) - if l = j then pair (down k Φ) (on (A j) Φ) else 0 := fun j => by
    have t1 : Tame (if k = j then on (A j) Φ else 0) := by split_ifs; exacts [a j, tame_zero]
    have t2 : Tame (if l = j then on (A j) Φ else 0) := by split_ifs; exacts [a j, tame_zero]
    have p1 : pair (up j (down k (on (A j) Φ))) (down l Φ) = pair (down k Φ) (down l (down j (on (adjoint (A j)) Φ))) := by
      have := pair_on (adjoint (A j)) (down k Φ) (down j (down l Φ))
      rw [adjoint_adjoint] at this
      rw [pair_move, down_on, this, down_on, down_on, down_down j l]
    have p2 : pair (down k (down j (on (adjoint (A j)) Φ))) (down l Φ) = pair (down k Φ) (up j (down l (on (A j) Φ))) := by
      rw [down_down, ← pair_move', down_on, pair_on, down_on, up_on]
    have p3 : pair (if k = j then on (A j) Φ else 0) (down l Φ) = if k = j then pair (on (A j) Φ) (down l Φ) else 0 := by
      split_ifs
      · rfl
      · rw [← pair_conj, pair_zero, map_zero]
    rw [map_add, map_add, pair_add' dl (((a j).up j).down k) (((b j).down j).down k), pair_add dk (((a j).up j).down l) (((b j).down j).down l), down_up, down_up, pair_add' dl (((a j).down k).up j) t1, pair_add dk (((a j).down l).up j) t2, p1, p2, p3, pair_if]
    ring
  rw [acts_parts, map_sum, map_sum, pair_sum' _ dl fun j => (((a j).up j).add ((b j).down j)).down k, pair_sum _ dk fun j => (((a j).up j).add ((b j).down j)).down l, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => each j, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]

/-- The mean number of quanta in the wave `k`. -/
noncomputable def quanta (Φ : (κ →₀ ℕ) → W) (k : κ) : ℝ := ∑' n, n k * ‖Φ n‖ ^ 2

omit [Fintype κ] [DecidableEq κ] [CompleteSpace W] [InnerProductSpace ℂ W] in
theorem quanta_nonneg (Φ : (κ →₀ ℕ) → W) (k : κ) : 0 ≤ quanta Φ k := tsum_nonneg fun _ => by positivity

omit [Fintype κ] [DecidableEq κ] [CompleteSpace W] in
theorem len_quanta (Φ : (κ →₀ ℕ) → W) (k : κ) : len (down k Φ) = √(quanta Φ k) := by rw [quanta, ← len_down, Real.sqrt_sq (len_nonneg _)]

omit [DecidableEq κ] [CompleteSpace W] in
/-- What one quantum of one wave does, for a state of length one. -/
theorem one_small (tame : Tame Φ) (B : W →L[ℂ] W) (l : κ) {u : (κ →₀ ℕ) → W} (hu : Tame u) : ‖pair u (down l (on B Φ))‖ ≤ len u * (‖B‖ * √(quanta Φ l)) := by
  refine (pair_le hu ((tame.on B).down l)).trans (mul_le_mul_of_nonneg_left ?_ (len_nonneg _))
  rw [down_on, ← len_quanta]
  exact len_on (tame.down l) B

/-- **Two quanta from two waves are nearly not in step.** -/
theorem twice_small (tame : Tame Φ) (one : len Φ = 1) (h : Timeless f R A E Φ) (pos : ∀ k, 0 < f k) (k l : κ) : (f k + f l) * ‖pair Φ (down k (down l Φ))‖ ≤ ‖A k‖ * √(quanta Φ l) + ‖A l‖ * √(quanta Φ k) := by
  have e := congrArg norm (twice tame h k l)
  rw [twice_left tame, norm_mul, Complex.norm_real, Real.norm_of_nonneg (add_pos (pos k) (pos l)).le, norm_neg] at e
  rw [e]
  have a := one_small tame (A k) l tame
  have b := one_small tame (A l) k tame
  rw [one, one_mul] at a b
  exact (norm_add_le _ _).trans (add_le_add a b)

/-- **Two waves with different frequencies are nearly not in step.** -/
theorem across_small (tame : Tame Φ) (one : len Φ = 1) (h : Timeless f R A E Φ) (k l : κ) : |f l - f k| * ‖pair (down k Φ) (down l Φ)‖ ≤ ‖A k‖ * √(quanta Φ l) + ‖A l‖ * √(quanta Φ k) := by
  have e := congrArg norm (across tame h k l)
  rw [across_left tame, norm_mul, Complex.norm_real, Real.norm_eq_abs] at e
  rw [e]
  have a := pair_le (tame.on (A k)) (tame.down l)
  have b := pair_le (tame.down k) (tame.on (A l))
  have a' := len_on tame (A k)
  have b' := len_on tame (A l)
  rw [one, mul_one] at a' b'
  rw [len_quanta] at a b
  have a2 := mul_le_mul_of_nonneg_right a' (Real.sqrt_nonneg (quanta Φ l))
  have b2 := mul_le_mul_of_nonneg_left b' (Real.sqrt_nonneg (quanta Φ k))
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- The amplitude of the light `z` for a body with the couplings `r k`. -/
noncomputable def felt (r : κ → ℝ) (z : κ → ℂ) : ℂ := ∑ k, (r k : ℂ) * z k

/-- **The field** that a body with the couplings `r k` feels in the light with the amplitudes `z`. -/
noncomputable def field (r : κ → ℝ) (z : κ → ℂ) : ℝ := 2 * (felt r z).re

/-- One quantum more, shared by the waves with the numbers `r k`. -/
noncomputable def mix (r : κ → ℝ) (Φ : (κ →₀ ℕ) → W) : (κ →₀ ℕ) → W := ∑ k, (r k : ℂ) • up k Φ

omit [DecidableEq κ] [CompleteSpace W] in
theorem mix_tame (tame : Tame Φ) (r : κ → ℝ) : Tame (mix r Φ) := tame_sum _ fun k _ => (tame.up k).smul _

/-- One quantum more is one more factor for the light that is found. -/
theorem seen_mix (tame : Tame Φ) (r : κ → ℝ) (z : κ → ℂ) : seen (mix r Φ) z = conj (felt r z) • seen Φ z := by
  have into : ∀ k, HasSum (fun n => amp n z • up k Φ n) (conj (z k) • seen Φ z) := fun k => by
    refine ((raise_one k).hasSum_iff fun n hn => ?_).mp ?_
    · rw [up_at, not_raised hn]
      simp
    · refine ((seen_sum tame.sq z).const_smul (conj (z k))).congr_fun fun n => ?_
      simp only [Function.comp_apply]
      rw [up_at, raised, add_tsub_cancel_right, smul_smul, smul_smul, ← amp_more, mul_comm]
  have a := hasSum_sum (s := Finset.univ) fun k _ => (into k).const_smul (r k : ℂ)
  have b : (fun n => ∑ k, (r k : ℂ) • amp n z • up k Φ n) = fun n => amp n z • mix r Φ n := funext fun n => by
    rw [mix, Finset.sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  rw [b] at a
  rw [(seen_sum (mix_tame tame r).sq z).unique a, felt, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, map_mul, Complex.conj_ofReal]

omit [CompleteSpace W] in
theorem field_parts (c : ℂ) (x : W) : (2 * c.re) ^ 2 * ‖x‖ ^ 2 = 2 * ‖conj c • x‖ ^ 2 + 2 * (⟪conj c • conj c • x, x⟫_ℂ).re := by
  have n : ‖c‖ ^ 2 = c.re * c.re + c.im * c.im := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have e : (⟪conj c • conj c • x, x⟫_ℂ).re = (c.re * c.re - c.im * c.im) * ‖x‖ ^ 2 := by
    rw [inner_smul_left, inner_smul_left, Complex.conj_conj, inner_self_eq_norm_sq_to_K, ← mul_assoc]
    have := Complex.re_mul_ofReal (c * c) (‖x‖ ^ 2)
    rw [Complex.mul_re, Complex.ofReal_pow] at this
    exact this
  rw [norm_smul, RCLike.norm_conj, mul_pow ‖c‖, n, e]
  ring

/-- **The mean square of the field in the light that is found**, in overlaps of the state. -/
theorem field_overlaps (tame : Tame Φ) (r : κ → ℝ) : Integrable (fun z => field r z ^ 2 * ‖seen Φ z‖ ^ 2) (area κ) ∧ ∫ z, field r z ^ 2 * ‖seen Φ z‖ ^ 2 ∂(area κ) = 2 * len (mix r Φ) ^ 2 + 2 * (pair (mix r (mix r Φ)) Φ).re := by
  have t1 := mix_tame tame r
  have t2 := mix_tame t1 r
  have m0 := (Asklight.seen_norm tame.sq).1
  have m1 := Asklight.seen_norm t1.sq
  have m2 := (Asklight.seen_norm t2.sq).1
  have i1 : Integrable (fun z => ‖seen (mix r Φ) z‖ ^ 2) (area κ) := m1.1.integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun z => ⟪seen (mix r (mix r Φ)) z, seen Φ z⟫_ℂ) (area κ) :=
    ((m2.integrable_norm_pow two_ne_zero).add (m0.integrable_norm_pow two_ne_zero)).mono' (m2.aestronglyMeasurable.inner m0.aestronglyMeasurable) (Eventually.of_forall fun z => (norm_inner_le_norm _ _).trans (by
      show _ ≤ ‖seen (mix r (mix r Φ)) z‖ ^ 2 + ‖seen Φ z‖ ^ 2
      nlinarith [sq_nonneg (‖seen (mix r (mix r Φ)) z‖ - ‖seen Φ z‖), sq_nonneg ‖seen (mix r (mix r Φ)) z‖, sq_nonneg ‖seen Φ z‖]))
  have e : (fun z => field r z ^ 2 * ‖seen Φ z‖ ^ 2) = fun z => 2 * ‖seen (mix r Φ) z‖ ^ 2 + 2 * (⟪seen (mix r (mix r Φ)) z, seen Φ z⟫_ℂ).re := funext fun z => by
    rw [seen_mix t1, seen_mix tame, field, field_parts]
  have o := row_overlap (amp_apart (κ := κ)) t2.sq tame.sq (Eventually.of_forall (seen_sum t2.sq)) (Eventually.of_forall (seen_sum tame.sq))
  have i3 : Integrable (fun z => (⟪seen (mix r (mix r Φ)) z, seen Φ z⟫_ℂ).re) (area κ) := i2.re
  rw [e]
  refine ⟨(i1.const_mul 2).add (i3.const_mul 2), ?_⟩
  rw [integral_add (i1.const_mul 2) (i3.const_mul 2), integral_const_mul, integral_const_mul, m1.2, ← len_sq]
  congr 2
  exact (integral_re i2).trans (congrArg Complex.re o.tsum_eq.symm)

omit [CompleteSpace W] in
/-- The overlaps for all pairs of waves. -/
theorem mix_pairs (tame : Tame Φ) (one : len Φ = 1) (r : κ → ℝ) : 2 * len (mix r Φ) ^ 2 + 2 * (pair (mix r (mix r Φ)) Φ).re = ∑ k, ∑ l, r k * r l * (2 * (pair (down l Φ) (down k Φ)).re + (if k = l then 2 else 0) + 2 * (pair Φ (down l (down k Φ))).re) := by
  have t1 := mix_tame tame r
  have a : len (mix r Φ) ^ 2 = ∑ k, ∑ l, r k * r l * ((pair (down l Φ) (down k Φ)).re + if k = l then 1 else 0) := by
    have p := pair_self (mix r Φ)
    have q : pair (mix r Φ) (mix r Φ) = ∑ k, ∑ l, ((r k * r l : ℝ) : ℂ) * (pair (down l Φ) (down k Φ) + if k = l then 1 else 0) := by
      refine (pair_sum' _ t1 fun k => (tame.up k).smul _).trans ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mix, pair_sum _ ((tame.up k).smul _) fun l => (tame.up l).smul _]
      refine Finset.sum_congr rfl fun l _ => ?_
      have t : Tame (if k = l then Φ else 0) := by split_ifs; exacts [tame, tame_zero]
      rw [pair_smul, pair_smul', Complex.conj_ofReal, pair_move, down_up, pair_add tame ((tame.down k).up l) t, pair_move', pair_if, pair_self, one]
      push_cast
      ring_nf
    rw [q] at p
    have := congrArg Complex.re p
    rw [Complex.ofReal_re] at this
    rw [← this, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.re_ofReal_mul, Complex.add_re]
    split_ifs <;> simp
  have b : (pair (mix r (mix r Φ)) Φ).re = ∑ k, ∑ l, r k * r l * (pair Φ (down l (down k Φ))).re := by
    refine (congrArg Complex.re (pair_sum' _ tame fun k => (t1.up k).smul _)).trans ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pair_smul', Complex.conj_ofReal, pair_move, mix, pair_sum' _ (tame.down k) fun l => (tame.up l).smul _, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pair_smul', Complex.conj_ofReal, pair_move, Complex.re_ofReal_mul, mul_assoc]
  rw [a, b, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

/-- **The mean square of the field in the light that is found.** `Φ` is any solution of the equation without time with the length one, in which every power of the number of quanta has a finite mean. All frequencies, and all differences of two frequencies, are at least `γ > 0`. The body has any couplings `r k`. The interaction `A` can also be that of many other bodies. The mean square of the field is `2 * ∑ r k ^ 2 * (quanta Φ k + 1)`, up to an error that is known. -/
theorem field_mean (tame : Tame Φ) (one : len Φ = 1) (h : Timeless f R A E Φ) {γ : ℝ} (γ0 : 0 < γ) (low : ∀ k, γ ≤ f k) (gaps : ∀ k l, k ≠ l → γ ≤ |f k - f l|) (r : κ → ℝ) :
    |∫ z, field r z ^ 2 * ‖seen Φ z‖ ^ 2 ∂(area κ) - 2 * ∑ k, r k ^ 2 * (quanta Φ k + 1)| ≤ 6 / γ * (∑ k, |r k| * ‖A k‖) * ∑ k, |r k| * √(quanta Φ k) := by
  rw [(field_overlaps tame r).2, mix_pairs tame one]
  have main : 2 * ∑ k, r k ^ 2 * (quanta Φ k + 1) = ∑ k, ∑ l, r k * r l * if k = l then 2 * quanta Φ k + 2 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  rw [main, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  have each : ∀ k l, |r k * r l * (2 * (pair (down l Φ) (down k Φ)).re + (if k = l then 2 else 0) + 2 * (pair Φ (down l (down k Φ))).re - if k = l then 2 * quanta Φ k + 2 else 0)| ≤ 3 / γ * (|r k| * ‖A k‖ * (|r l| * √(quanta Φ l)) + |r l| * ‖A l‖ * (|r k| * √(quanta Φ k))) := fun k l => by
    set B := ‖A k‖ * √(quanta Φ l) + ‖A l‖ * √(quanta Φ k) with hB
    have B0 : 0 ≤ B := by positivity
    have p1 : 2 * |(pair Φ (down l (down k Φ))).re| ≤ B / γ := by
      have a := twice_small tame one h (fun k => γ0.trans_le (low k)) l k
      have b := Complex.abs_re_le_norm (pair Φ (down l (down k Φ)))
      have c := mul_le_mul_of_nonneg_right (add_le_add (low l) (low k)) (norm_nonneg (pair Φ (down l (down k Φ))))
      rw [le_div_iff₀ γ0]
      nlinarith
    have p2 : |2 * (pair (down l Φ) (down k Φ)).re + (if k = l then 2 else 0) - if k = l then 2 * quanta Φ k + 2 else 0| ≤ 2 * (B / γ) := by
      split_ifs with e
      · subst e
        have : (pair (down k Φ) (down k Φ)).re = quanta Φ k := by rw [pair_self, Complex.ofReal_re, len_down]; rfl
        rw [this, sub_self, abs_zero]
        positivity
      · have a := across_small tame one h l k
        have b := Complex.abs_re_le_norm (pair (down l Φ) (down k Φ))
        have c := mul_le_mul_of_nonneg_right (gaps k l e) (norm_nonneg (pair (down l Φ) (down k Φ)))
        rw [add_zero, sub_zero, abs_mul, abs_two]
        refine mul_le_mul_of_nonneg_left (b.trans ?_) zero_le_two
        rw [le_div_iff₀ γ0]
        linarith
    rw [abs_mul, abs_mul]
    have s := abs_add_le (2 * (pair (down l Φ) (down k Φ)).re + (if k = l then 2 else 0) - if k = l then 2 * quanta Φ k + 2 else 0) (2 * (pair Φ (down l (down k Φ))).re)
    rw [abs_mul 2 (pair Φ _).re, abs_two] at s
    rw [show 2 * (pair (down l Φ) (down k Φ)).re + (if k = l then 2 else 0) + 2 * (pair Φ (down l (down k Φ))).re - (if k = l then 2 * quanta Φ k + 2 else 0) = 2 * (pair (down l Φ) (down k Φ)).re + (if k = l then 2 else 0) - (if k = l then 2 * quanta Φ k + 2 else 0) + 2 * (pair Φ (down l (down k Φ))).re by ring]
    refine (mul_le_mul_of_nonneg_left (s.trans (add_le_add p2 p1)) (by positivity)).trans_eq ?_
    rw [hB]
    ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => each k l)).trans_eq ?_)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

omit [DecidableEq κ] in
/-- **The force on a body** that acts on the wave `k` by `r k • d`, where `d` has the square one. Its size is the size of the field. -/
theorem push_body {d : W →L[ℂ] W} (sym : adjoint d = d) (sq : d * d = 1) (r : κ → ℝ) (z : κ → ℂ) (x : W) : ‖push (fun k => (r k : ℂ) • d) z x‖ ^ 2 = field r z ^ 2 * ‖x‖ ^ 2 := by
  have long : ‖d x‖ = ‖x‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    have k : ⟪d x, d x⟫_ℂ = ⟪x, x⟫_ℂ := by rw [← adjoint_inner_right, sym, ← ContinuousLinearMap.mul_apply, sq, ContinuousLinearMap.one_apply]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at k
    exact_mod_cast k
  have e : push (fun k => (r k : ℂ) • d) z x = ((field r z : ℝ) : ℂ) • d x := by
    have c : ((field r z : ℝ) : ℂ) = conj (felt r z) + felt r z := by
      rw [add_comm, Complex.add_conj, field]
    rw [push, ContinuousLinearMap.sum_apply, c, felt, map_sum, ← Finset.sum_add_distrib, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearIsometryEquiv.map_smulₛₗ, sym, Complex.conj_ofReal, map_mul, Complex.conj_ofReal]
    simp only [ContinuousLinearMap.smul_apply, smul_smul, ← add_smul]
    congr 1
    ring
  rw [e, norm_smul, long, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

#print axioms swing
#print axioms energy_more
#print axioms inner_roots
#print axioms twice
#print axioms across
#print axioms pair_if
#print axioms twice_left
#print axioms across_left
#print axioms quanta_nonneg
#print axioms len_quanta
#print axioms one_small
#print axioms twice_small
#print axioms across_small
#print axioms mix_tame
#print axioms seen_mix
#print axioms field_parts
#print axioms field_overlaps
#print axioms mix_pairs
#print axioms field_mean
#print axioms push_body
end Lightforce
