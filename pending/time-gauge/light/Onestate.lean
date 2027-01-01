import Populated
import Lawstands

/- **One state with everything in it.** Here is a universe written down in full. Space is closed. There are light and an atom that act on each other, and there is the size of the universe. Its state obeys the constraint, so it never changes. The size has one fixed mean, and the dipole of the atom is zero, for ever. This state is a mixture of histories. In them the universe begins small, grows and shrinks again as Friedmann's equation says. Two waves of the light go on. The atom obeys Schrödinger's equation in one of them, and its dipole turns with this wave as far as an atom can turn. The other wave shows how much time has gone since the beginning. -/
namespace Onestate
open scoped InnerProductSpace ComplexConjugate
open Overall OneTime Within Unfolds Matched Allwaves Inlight ContinuousLinearMap
open Histories hiding push
open Accord hiding only
open Stored Waveclocks Overtones Travels Anyroom MeasureTheory
open Atomlight Truecounts Strength Truelight Populated
open Friedmann (link link_le link_ge step step_at)

section bounds
variable {κ : Type*} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- What is never negative in the rest of the universe is never negative with the light beside it. -/
theorem beside_nonneg {B : W →L[ℂ] W} (h : ∀ x : W, 0 ≤ (⟪x, B x⟫_ℂ).re) (v : Field κ W) : 0 ≤ (⟪v, beside (κ := κ) B v⟫_ℂ).re := by
  rw [L2.inner_def]
  have e : (∫ n, ⟪v n, beside (κ := κ) B v n⟫_ℂ ∂Measure.count).re = ∫ n, (⟪v n, beside (κ := κ) B v n⟫_ℂ).re ∂Measure.count := (Complex.reCLM.integral_comp_comm (L2.integrable_inner v (beside (κ := κ) B v))).symm
  rw [e]
  exact integral_nonneg fun n => by rw [beside_at]; exact h _

/-- Every number can be turned until it is real and not negative. -/
theorem straight (a : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ z * a = (‖a‖ : ℂ) := by
  rcases eq_or_ne a 0 with rfl | h
  · exact ⟨1, by simp, by simp⟩
  · have n : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    refine ⟨conj a / ‖a‖, ?_, ?_⟩
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)]
    · rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, div_eq_iff n]
      push_cast
      ring

/-- **A swing that is never larger than the constant part.** If this holds for the rest of the universe alone, it holds with the light beside it. -/
theorem lift {A D : W →L[ℂ] W} (h : ∀ x : W, 2 * ‖⟪x, A x⟫_ℂ‖ ≤ (⟪x, D x⟫_ℂ).re) (v : Field κ W) : 2 * ‖⟪v, beside (κ := κ) A v⟫_ℂ‖ ≤ (⟪v, beside (κ := κ) D v⟫_ℂ).re := by
  obtain ⟨z, z1, hz⟩ := straight ⟪v, beside (κ := κ) A v⟫_ℂ
  have p := beside_nonneg (κ := κ) (B := D + (-2 * z) • A) (fun x => by
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right, Complex.add_re]
    have a := (Complex.abs_re_le_norm (-2 * z * ⟪x, A x⟫_ℂ))
    rw [norm_mul, norm_mul, z1, mul_one, norm_neg, Complex.norm_ofNat] at a
    linarith [(abs_le.mp a).1, h x]) v
  rw [beside_add, beside_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right, mul_assoc, hz, Complex.add_re] at p
  have e : ((-2 : ℂ) * (‖⟪v, beside (κ := κ) A v⟫_ℂ‖ : ℂ)).re = -2 * ‖⟪v, beside (κ := κ) A v⟫_ℂ‖ := by rw [Complex.re_mul_ofReal]; simp
  rw [e] at p
  linarith

variable [Countable κ] [CompleteSpace W]

/-- **If a swing is tied to a wave as strongly as possible, it follows the wave in every history.** The histories are `x j`, and in them the wave `k` is at `z j`, up to `y` in the mean square. The quantity `A` never shows more than half of what `D` shows. In all histories together `D` shows `F`, and `A` is tied to the wave nearly as strongly as this allows: the tie `c` is at least `(F - e) / 2`. Then in the average over the histories `A` shows nearly half of what `D` shows, times the position of the wave. -/
theorem locked {A D : W →L[ℂ] W} (le : ∀ v : Field κ W, 2 * ‖⟪v, beside (κ := κ) A v⟫_ℂ‖ ≤ (⟪v, beside (κ := κ) D v⟫_ℂ).re) {J : Type*} [Fintype J] {x : J → Field κ W} {z : J → ℂ} (z1 : ∀ j, ‖z j‖ = 1) (one : ∑ j, ‖x j‖ ^ 2 = 1) {k : κ} {y a eA eD F e : ℝ} {c : ℂ} (y0 : 0 ≤ y) (hA : ‖A‖ ≤ a)
    (goes : ∑ j, ‖hand k (x j) - z j • x j‖ ^ 2 ≤ y ^ 2) (showsA : ‖∑ j, ⟪hand k (x j), beside A (x j)⟫_ℂ - c‖ ≤ eA) (showsD : |∑ j, (⟪x j, beside D (x j)⟫_ℂ).re - F| ≤ eD) (tie : F - e ≤ 2 * c.re) :
    ∑ j, ‖2 * ⟪x j, beside A (x j)⟫_ℂ - z j * (⟪x j, beside D (x j)⟫_ℂ).re‖ ≤ √(2 * (F + eD) * (e + 2 * eA + 2 * (y * a) + eD)) := by
  set E : J → ℝ := fun j => (⟪x j, beside D (x j)⟫_ℂ).re with hE
  set d : J → ℂ := fun j => ⟪x j, beside A (x j)⟫_ℂ with hd
  set q : J → ℂ := fun j => 2 * (conj (z j) * d j) with hq
  have a0 : 0 ≤ a := (norm_nonneg _).trans hA
  have qle : ∀ j, ‖q j‖ ≤ E j := fun j => by
    simp only [hq, norm_mul, RCLike.norm_conj, z1, one_mul, Complex.norm_ofNat]
    exact le (x j)
  have miss : ‖∑ j, conj (z j) * d j - ∑ j, ⟪hand k (x j), beside A (x j)⟫_ℂ‖ ≤ y * a := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le (f := fun j => conj (z j) * d j - ⟪hand k (x j), beside A (x j)⟫_ℂ) (n := fun j => ‖hand k (x j) - z j • x j‖ * (a * ‖x j‖)) _ fun j _ => ?_).trans ?_
    · have h : conj (z j) * d j - ⟪hand k (x j), beside A (x j)⟫_ℂ = -⟪hand k (x j) - z j • x j, beside A (x j)⟫_ℂ := by rw [inner_sub_left, inner_smul_left]; ring
      change ‖conj (z j) * d j - ⟪hand k (x j), beside A (x j)⟫_ℂ‖ ≤ ‖hand k (x j) - z j • x j‖ * (a * ‖x j‖)
      rw [h, norm_neg]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((beside_norm A).trans hA) (norm_nonneg _))) (norm_nonneg _))
    · refine cs y0 a0 goes ?_
      simp only [mul_pow]
      rw [← Finset.mul_sum, one, mul_one]
  have F0 : 0 ≤ ∑ j, E j := Finset.sum_nonneg fun j _ => (norm_nonneg _).trans (qle j)
  have sums := abs_le.mp showsD
  have short : ∑ j, E j - (e + 2 * eA + 2 * (y * a) + eD) ≤ (∑ j, q j).re := by
    have r : (∑ j, q j).re = 2 * (∑ j, conj (z j) * d j).re := by
      rw [hq, ← Finset.mul_sum, Complex.mul_re]
      simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    have m := (abs_le.mp ((Complex.abs_re_le_norm _).trans miss)).1
    have n := (abs_le.mp ((Complex.abs_re_le_norm _).trans showsA)).1
    rw [Complex.sub_re] at m n
    rw [r]
    linarith [sums.2]
  have big : 0 ≤ e + 2 * eA + 2 * (y * a) + eD := by
    have : (∑ j, q j).re ≤ ∑ j, E j := by rw [Complex.re_sum]; exact Finset.sum_le_sum fun j _ => (Complex.re_le_norm _).trans (qle j)
    linarith
  refine (Finset.sum_le_sum fun j _ => ?_).trans ((Friedmann.near qle rfl short).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith [sums.2]) big)))
  have ww : z j * conj (z j) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, z1]; simp
  have h : 2 * d j - z j * (E j : ℂ) = -(z j * ((E j : ℂ) - q j)) := by rw [hq]; linear_combination (-2 * d j) * ww
  rw [h, norm_neg, norm_mul, z1, one_mul]

end bounds

section size
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

/-- The part of the state in the level `m` of the size. -/
noncomputable abbrev lev (x : Field Unit Q) (m : ℕ) : Q := x (Finsupp.single () m)

theorem grow_parts (C : ℕ) (x : Field Unit Q) : grow C x = ∑ m ∈ Finset.range C, (link m : ℂ) • (only (Finsupp.single () (m + 1)) (lev x m) : Field Unit Q) := by
  classical
  have c : (C + 2 : ℝ) ≠ 0 := by positivity
  refine same fun n => ?_
  obtain ⟨j, rfl⟩ : ∃ j, n = Finsupp.single () j := ⟨n (), Finsupp.unique_ext (by simp)⟩
  have r : (∑ m ∈ Finset.range C, (link m : ℂ) • (only (Finsupp.single () (m + 1)) (lev x m) : Field Unit Q) : Field Unit Q) (Finsupp.single () j) = ∑ m ∈ Finset.range C, if m + 1 = j then (link m : ℂ) • lev x m else 0 := by
    rw [at_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [at_smul, only_at]
    by_cases e : m + 1 = j
    · subst e; simp
    · rw [if_neg (fun h => e (Finsupp.single_injective () h).symm), if_neg e, smul_zero]
  rw [r, grow, ContinuousLinearMap.smul_apply, at_smul, ContinuousLinearMap.mul_apply, hand_take]
  cases j with
  | zero =>
    rw [put_none _ _ (by simp), smul_zero, Finset.sum_eq_zero fun m _ => if_neg (Nat.succ_ne_zero m)]
  | succ j =>
    rw [Finsupp.single_add, put_at, shade_at, smul_smul, rise, Finsupp.single_eq_same]
    split_ifs with h
    · rw [Finset.sum_eq_single j (fun b _ hb => if_neg fun e => hb (Nat.succ_injective e)) (fun e => absurd (Finset.mem_range.mpr h) e), if_pos rfl, ← Complex.ofReal_mul, mul_div_cancel₀ _ c]
    · rw [Finset.sum_eq_zero fun m hm => if_neg fun e => h (by have := Finset.mem_range.mp hm; omega)]
      simp

omit [CompleteSpace Q] in
theorem stay_parts (C : ℕ) (x : Field Unit Q) : stay C x = ∑ m ∈ Finset.range (C + 1), ((2 * m + 3 / 2 : ℝ) : ℂ) • (only (Finsupp.single () m) (lev x m) : Field Unit Q) := by
  classical
  have c : (2 * C + 3 / 2 : ℝ) ≠ 0 := by positivity
  refine same fun n => ?_
  obtain ⟨j, rfl⟩ : ∃ j, n = Finsupp.single () j := ⟨n (), Finsupp.unique_ext (by simp)⟩
  have r : (∑ m ∈ Finset.range (C + 1), ((2 * m + 3 / 2 : ℝ) : ℂ) • (only (Finsupp.single () m) (lev x m) : Field Unit Q) : Field Unit Q) (Finsupp.single () j) = ∑ m ∈ Finset.range (C + 1), if m = j then ((2 * m + 3 / 2 : ℝ) : ℂ) • lev x m else 0 := by
    rw [at_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [at_smul, only_at]
    by_cases e : m = j
    · subst e; simp
    · rw [if_neg (fun h => e (Finsupp.single_injective () h).symm), if_neg e, smul_zero]
  rw [r, stay, ContinuousLinearMap.smul_apply, at_smul, shade_at, smul_smul, hold, Finsupp.single_eq_same]
  split_ifs with h
  · rw [Finset.sum_eq_single j (fun b _ hb => if_neg hb) (fun e => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h)) e), if_pos rfl, ← Complex.ofReal_mul, mul_div_cancel₀ _ c]
  · rw [Finset.sum_eq_zero fun m hm => if_neg fun e => h (by have := Finset.mem_range.mp hm; omega)]
    simp

/-- **The swing of the size is never larger than its constant part.** So the mean squared size is never negative. -/
theorem size_le (C : ℕ) (x : Field Unit Q) : 2 * ‖⟪x, grow C x⟫_ℂ‖ ≤ (⟪x, stay C x⟫_ℂ).re := by
  have o : ∀ (m : ℕ) (q : Q), ⟪x, (only (Finsupp.single () m) q : Field Unit Q)⟫_ℂ = ⟪lev x m, q⟫_ℂ := fun m q => by
    rw [← inner_conj_symm, only_inner, inner_conj_symm]
  set q : ℕ → ℝ := fun m => ‖lev x m‖ ^ 2 with hq
  have s : (⟪x, stay C x⟫_ℂ).re = ∑ m ∈ Finset.range (C + 1), (2 * (m : ℝ) + 3 / 2) * q m := by
    rw [stay_parts, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_smul_right, o, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K, hq]
    norm_cast
  have g : ⟪x, grow C x⟫_ℂ = ∑ m ∈ Finset.range C, (link m : ℂ) * ⟪lev x (m + 1), lev x m⟫_ℂ := by
    rw [grow_parts, inner_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [inner_smul_right, o]
  have each : ∀ m ∈ Finset.range C, ‖(link m : ℂ) * ⟪lev x (m + 1), lev x m⟫_ℂ‖ ≤ (m + 5 / 4) * ((q (m + 1) + q m) / 2) := fun m _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [link_ge m, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])]
    refine mul_le_mul (link_le m) ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) (by positivity)
    simp only [hq]
    nlinarith [sq_nonneg (‖lev x (m + 1)‖ - ‖lev x m‖)]
  have all : ∀ M : ℕ, 2 * ∑ m ∈ Finset.range M, ((m : ℝ) + 5 / 4) * ((q (m + 1) + q m) / 2) + (M + 5 / 4) * q M ≤ ∑ m ∈ Finset.range (M + 1), (2 * (m : ℝ) + 3 / 2) * q m := fun M => by
    induction M with
    | zero =>
      have : 0 ≤ q 0 := sq_nonneg _
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, Finset.sum_range_one, Nat.cast_zero]
      linarith
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ _ (M + 1)]
      push_cast
      linarith
  have q0 : 0 ≤ q C := sq_nonneg _
  have := mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ each) (zero_le_two (α := ℝ))
  rw [g, s]
  linarith [all C, mul_nonneg (by positivity : (0 : ℝ) ≤ C + 5 / 4) q0]

end size

section state
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {Gu Gl : ℕ → W} {k l : κ} {n₀ : κ →₀ ℕ}

/-- **The state of the universe.** It is an even sum of `K` terms. In the term `i` the size is in the level `M + i`, and the wave `k` has `i` more quanta than in the pattern `n₀`. The atom shares one quantum with the wave `l`: either it is up, or it is down and the wave has one quantum more. `Gu m` is the state in which the size is in the level `m` and the atom is up, and `Gl m` is the one in which the atom is low. -/
noncomputable def cosmos (Gu Gl : ℕ → W) (k l : κ) (n₀ : κ →₀ ℕ) (M K : ℕ) : Field κ W := ((√K : ℝ) : ℂ)⁻¹ • ∑ i ∈ Finset.range K, shared (Gu (M + i)) (Gl (M + i)) l (n₀ + Finsupp.single k i)

omit [Countable κ] in
/-- The same state, sorted by the level of the atom. In each of the two parts light and size are in the state with a big bang. -/
theorem cosmos_two (M K : ℕ) : cosmos Gu Gl k l n₀ M K = ((√2 : ℝ) : ℂ)⁻¹ • (Friedmann.burst Gu k n₀ M K + Friedmann.burst Gl k (n₀ + Finsupp.single l 1) M K) := by
  have e : ∀ i, shared (Gu (M + i)) (Gl (M + i)) l (n₀ + Finsupp.single k i) = ((√2 : ℝ) : ℂ)⁻¹ • (Friedmann.term Gu k n₀ M i + Friedmann.term Gl k (n₀ + Finsupp.single l 1) M i) := fun i => by
    rw [shared, Friedmann.term, Friedmann.term, add_right_comm]
  rw [cosmos, Finset.sum_congr rfl fun i _ => e i, ← Finset.smul_sum, Finset.sum_add_distrib, smul_comm, smul_add, Friedmann.burst, Friedmann.burst]

variable [CompleteSpace W]

/-- **The size and an atom, as far as they are needed.** `R` is the law of size and atom. The atom has two levels, and `p` asks whether it is up. `A` and `D` are the two parts of the squared size, the one that goes a level up and the one that stays. `B` is the dipole of the atom: it leads from the upper level to the lower one. `g` leads back, with the strength `a`. The lower level of the atom has the energy `e` and the upper one `e + ω`. The level `m` of the size has the energy `-2 m`. Levels of the size above `C` are left out. -/
structure Stage (R : ℝ → W ≃ₗᵢ[ℂ] W) (Gu Gl : ℕ → W) (p A D B g : W →L[ℂ] W) (C : ℕ) (a e ω : ℝ) : Prop where
  hu : Orthonormal ℂ Gu
  hl : Orthonormal ℂ Gl
  sym : adjoint p = p
  on : ∀ m, p (Gu m) = Gu m
  off : ∀ m, p (Gl m) = 0
  pA : A * p = p * A
  pD : D * p = p * D
  growsu : ∀ m < C, A (Gu m) = (link m : ℂ) • Gu (m + 1)
  growsl : ∀ m < C, A (Gl m) = (link m : ℂ) • Gl (m + 1)
  staysu : ∀ m ≤ C, D (Gu m) = ((2 * m + 3 / 2 : ℝ) : ℂ) • Gu m
  staysl : ∀ m ≤ C, D (Gl m) = ((2 * m + 3 / 2 : ℝ) : ℂ) • Gl m
  dips : ∀ m, B (Gu m) = Gl m
  rests : ∀ m, B (Gl m) = 0
  lifts : ∀ m, g (Gl m) = (a : ℂ) • Gu m
  top : ∀ m, g (Gu m) = 0
  drops : ∀ m, adjoint g (Gu m) = (a : ℂ) • Gl m
  bottom : ∀ m, adjoint g (Gl m) = 0
  turnsu : ∀ (m : ℕ) t, R t (Gu m) = turn (-(e - 2 * m + ω) * t) • Gu m
  turnsl : ∀ (m : ℕ) t, R t (Gl m) = turn (-(e - 2 * m) * t) • Gl m
  leA : ∀ x, 2 * ‖⟪x, A x⟫_ℂ‖ ≤ (⟪x, D x⟫_ℂ).re
  leB : ∀ x, 2 * ‖⟪x, B x⟫_ℂ‖ ≤ (⟪x, (1 : W →L[ℂ] W) x⟫_ℂ).re
  normA : ‖A‖ ≤ C + 2
  normD : ‖D‖ ≤ 2 * C + 3 / 2
  normB : ‖B‖ ≤ 1

variable {p A D B g : W →L[ℂ] W} {C : ℕ} {a e ω : ℝ}

omit [Countable κ] [CompleteSpace W] in
theorem on_burst {X : W →L[ℂ] W} {G G' : ℕ → W} (h : ∀ m, X (G m) = G' m) (n : κ →₀ ℕ) (M K : ℕ) : beside (κ := κ) X (Friedmann.burst G k n M K) = Friedmann.burst G' k n M K := by
  rw [Friedmann.burst, map_smul, map_sum, Friedmann.burst]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Friedmann.term, beside_only, h, Friedmann.term]

omit [Countable κ] [CompleteSpace W] in
theorem no_burst {X : W →L[ℂ] W} {G : ℕ → W} (h : ∀ m, X (G m) = 0) (n : κ →₀ ℕ) (M K : ℕ) : beside (κ := κ) X (Friedmann.burst G k n M K) = 0 := by
  have z : ∀ m : κ →₀ ℕ, (only m (0 : W) : Field κ W) = 0 := fun m => by
    have := Friedmann.only_smul m (0 : ℂ) (0 : W)
    rwa [zero_smul, zero_smul] at this
  rw [Friedmann.burst, map_smul, map_sum, Finset.sum_eq_zero fun i _ => by rw [Friedmann.term, beside_only, h, z], smul_zero]

omit [Countable κ] in
/-- **Parts of the state with different levels of the atom are not connected** by anything that leaves the atom alone. -/
theorem Stage.parted (h : Stage R Gu Gl p A D B g C a e ω) {X : Field κ W →L[ℂ] Field κ W} (free : X * beside p = beside p * X) (n n' : κ →₀ ℕ) (M K : ℕ) : ⟪Friedmann.burst Gu k n M K, X (Friedmann.burst Gl k n' M K)⟫_ℂ = 0 ∧ ⟪Friedmann.burst Gl k n' M K, X (Friedmann.burst Gu k n M K)⟫_ℂ = 0 := by
  have u := on_burst (κ := κ) (k := k) h.on n M K
  have d := no_burst (κ := κ) (k := k) h.off n' M K
  have s : adjoint (beside (κ := κ) p) = beside p := by rw [beside_star, h.sym]
  have com : ∀ v, X (beside p v) = beside p (X v) := fun v => by rw [← ContinuousLinearMap.mul_apply, free, ContinuousLinearMap.mul_apply]
  constructor
  · nth_rw 1 [← u]
    rw [← adjoint_inner_right, s, ← com, d, map_zero, inner_zero_right]
  · rw [← u, com, ← adjoint_inner_left, s, d, inner_zero_left]

omit [Countable κ] in
/-- What leaves the atom alone shows in the state of the universe the mean of what it shows in the two parts. -/
theorem Stage.halves (h : Stage R Gu Gl p A D B g C a e ω) {X : Field κ W →L[ℂ] Field κ W} (free : X * beside p = beside p * X) (M K : ℕ) : ⟪cosmos Gu Gl k l n₀ M K, X (cosmos Gu Gl k l n₀ M K)⟫_ℂ = (⟪Friedmann.burst Gu k n₀ M K, X (Friedmann.burst Gu k n₀ M K)⟫_ℂ + ⟪Friedmann.burst Gl k (n₀ + Finsupp.single l 1) M K, X (Friedmann.burst Gl k (n₀ + Finsupp.single l 1) M K)⟫_ℂ) / 2 := by
  obtain ⟨x, y⟩ := h.parted (k := k) free n₀ (n₀ + Finsupp.single l 1) M K
  have q : conj (((√2 : ℝ) : ℂ)⁻¹) * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat, one_div]
  rw [cosmos_two, map_smul, map_add, inner_smul_left, inner_smul_right, ← mul_assoc, q, inner_add_left, inner_add_right, inner_add_right, x, y]
  ring

omit [Countable κ] in
/-- The state has the length one. -/
theorem Stage.one (h : Stage R Gu Gl p A D B g C a e ω) (M : ℕ) {K : ℕ} (K0 : K ≠ 0) : ‖cosmos Gu Gl k l n₀ M K‖ = 1 := by
  have a := h.halves (κ := κ) (k := k) (l := l) (n₀ := n₀) (X := 1) (by rw [one_mul, mul_one]) M K
  simp only [ContinuousLinearMap.one_apply] at a
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, Friedmann.burst_one h.hu M K0, Friedmann.burst_one h.hl M K0] at a
  have b : ‖cosmos Gu Gl k l n₀ M K‖ ^ 2 = 1 := by
    have c : ((‖cosmos Gu Gl k l n₀ M K‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; rw [show (‖cosmos Gu Gl k l n₀ M K‖ : ℂ) ^ 2 = _ from a]; norm_num
    exact_mod_cast c
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp b

/-- The matter acts only on the wave `l`. -/
noncomputable def only_l [DecidableEq κ] (g : W →L[ℂ] W) (l : κ) (j : κ) : W →L[ℂ] W := if j = l then g else 0

theorem glow_pair [DecidableEq κ] (g : W →L[ℂ] W) (N : κ → ℕ) (kl : k ≠ l) : glow (only_l g l) N {k, l} = glow (fun _ => g) N {l} := by
  have z : beside (κ := κ) (0 : W →L[ℂ] W) = 0 := ContinuousLinearMap.ext fun x => same fun n => by
    have o := at_smul (0 : ℂ) (0 : Field κ W) n
    rw [zero_smul, zero_smul] at o
    rw [beside_at, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply, o]
  rw [glow, glow, Finset.sum_pair kl, Finset.sum_singleton, only_l, only_l, if_neg kl, if_pos rfl, z, zero_mul, map_zero, add_zero, zero_add]

/-- **The state obeys the constraint.** Light, atom and size act on each other as `glow` says. The energies of light and matter, with the energy between them, are as large as the energy of the size with the other sign (`fits`). Then the law of the whole does nothing to the state. -/
theorem Stage.still [DecidableEq κ] (h : Stage R Gu Gl p A D B g C a e ω) {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {N : κ → ℕ} (kl : k ≠ l) (two : f k = 2) (tune : f l = ω) {M : ℕ} (hU : Evolves (law f R) U fun _ => glow (only_l g l) N {k, l}) (fits : energy f n₀ + e + ω + a * root (N l) (n₀ l + 1) = 2 * M) (K : ℕ) (t : ℝ) : U t (cosmos Gu Gl k l n₀ M K) = cosmos Gu Gl k l n₀ M K := by
  rw [glow_pair g N kl] at hU
  rw [cosmos, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have nl : (n₀ + Finsupp.single k i : κ →₀ ℕ) l = n₀ l := by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne kl.symm, add_zero]
  have s := Lawstands.shared_glow (κ := κ) (k := l) (h.lifts (M + i)) (h.top (M + i)) (h.drops (M + i)) (h.bottom (M + i)) N (n₀ + Finsupp.single k i)
  rw [nl] at s
  have r := Lawstands.sharp_rests hU s (p := fun t => turn (-(energy f (n₀ + Finsupp.single k i) + (e - 2 * ((M + i : ℕ) : ℝ)) + f l) * t)) (fun t => Lawstands.shared_turns (e := e - 2 * ((M + i : ℕ) : ℝ)) (fun t => by rw [tune]; exact h.turnsu (M + i) t) (fun t => h.turnsl (M + i) t) (n₀ + Finsupp.single k i) t) t
  rw [r, ← turn_add]
  have z : -(energy f (n₀ + Finsupp.single k i) + (e - 2 * ((M + i : ℕ) : ℝ)) + f l) * t + -(a * root (N l) (n₀ l + 1)) * t = 0 := by
    rw [energy_add, energy_one, two, tune]
    push_cast
    linear_combination (-t) * fits
  rw [z]
  simp [turn]

omit [Countable κ] [CompleteSpace W] in
/-- Two quantities that do the same on the levels of a state do the same to the state. -/
theorem alike {X Y : W →L[ℂ] W} {G : ℕ → W} {M K : ℕ} (h : ∀ i < K, X (G (M + i)) = Y (G (M + i))) (n : κ →₀ ℕ) : beside (κ := κ) X (Friedmann.burst G k n M K) = beside Y (Friedmann.burst G k n M K) := by
  rw [Friedmann.burst, map_smul, map_smul, map_sum, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [Friedmann.term, beside_only, beside_only, h i (Finset.mem_range.mp hi)]

/-- The hands of the waves and the size leave the atom alone. -/
theorem Stage.free (h : Stage R Gu Gl p A D B g C a e ω) {X : W →L[ℂ] W} (hX : X * p = p * X) (j : κ) : adjoint (hand (W := W) j) * beside X * beside p = beside p * (adjoint (hand (W := W) j) * beside X) := by
  have a : adjoint (hand (W := W) j) * beside p = beside p * adjoint (hand j) := by
    rw [hand_take]; exact (beside_put p _).symm
  have _ := h.sym
  rw [mul_assoc, ← beside_mul, hX, beside_mul, ← mul_assoc, a, mul_assoc]

/-- **The size is tied to the wave `k`** nearly as strongly as possible. `E = 2 M + K + 1 / 2` is the mean of the squared size. -/
theorem Stage.size_tied (h : Stage R Gu Gl p A D B g C a e ω) {M K : ℕ} (K0 : K ≠ 0) (cap : M + K ≤ C) : 2 * M + K + 1 / 2 - 2 * (2 * M + K + 1 / 2) / K ≤ 2 * (⟪hand k (cosmos Gu Gl k l n₀ M K), beside (κ := κ) A (cosmos Gu Gl k l n₀ M K)⟫_ℂ).re := by
  have x := h.halves (κ := κ) (k := k) (l := l) (n₀ := n₀) (h.free h.pA k) M K
  simp only [ContinuousLinearMap.mul_apply] at x
  obtain ⟨c, hc, lc⟩ := Friedmann.burst_tied (κ := κ) (k := k) (n₀ := n₀) h.hu K0 cap
  obtain ⟨d, hd, ld⟩ := Friedmann.burst_tied (κ := κ) (k := k) (n₀ := n₀ + Finsupp.single l 1) h.hl K0 cap
  rw [alike (κ := κ) (k := k) (Y := Friedmann.grow Gu C) (fun i hi => by rw [h.growsu _ (by omega), Friedmann.grow_level h.hu (by omega)]), hc, alike (κ := κ) (k := k) (Y := Friedmann.grow Gl C) (fun i hi => by rw [h.growsl _ (by omega), Friedmann.grow_level h.hl (by omega)]), hd, adjoint_inner_right] at x
  have r : (((c : ℂ) + d) / 2).re = (c + d) / 2 := by
    rw [show ((c : ℂ) + d) / 2 = (((c + d) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [x, r]
  linarith

omit [Countable κ] in
/-- The mean of the part of the squared size that stays is `E = 2 M + K + 1 / 2`. -/
theorem Stage.size_mean (h : Stage R Gu Gl p A D B g C a e ω) {M K : ℕ} (K0 : K ≠ 0) (cap : M + K ≤ C) : ⟪cosmos Gu Gl k l n₀ M K, beside (κ := κ) D (cosmos Gu Gl k l n₀ M K)⟫_ℂ = ((2 * M + K + 1 / 2 : ℝ) : ℂ) := by
  have x := h.halves (κ := κ) (k := k) (l := l) (n₀ := n₀) (X := beside D) (by rw [← beside_mul, h.pD, beside_mul]) M K
  have c := Friedmann.burst_stay (κ := κ) (k := k) (n₀ := n₀) h.hu K0 cap
  have d := Friedmann.burst_stay (κ := κ) (k := k) (n₀ := n₀ + Finsupp.single l 1) h.hl K0 cap
  rw [Friedmann.mean] at c d
  rw [alike (κ := κ) (k := k) (Y := Friedmann.stay Gu C) (fun i hi => by rw [h.staysu _ (by omega), Friedmann.stay_level h.hu (by omega)]), c, alike (κ := κ) (k := k) (Y := Friedmann.stay Gl C) (fun i hi => by rw [h.staysl _ (by omega), Friedmann.stay_level h.hl (by omega)]), d] at x
  rw [x]
  ring

/-- **The dipole of the atom is tied to the wave `l`** as strongly as possible. -/
theorem Stage.atom_tied (h : Stage R Gu Gl p A D B g C a e ω) (M : ℕ) {K : ℕ} (K0 : K ≠ 0) : ⟪hand l (cosmos Gu Gl k l n₀ M K), beside (κ := κ) B (cosmos Gu Gl k l n₀ M K)⟫_ℂ = 1 / 2 := by
  have q : conj (((√2 : ℝ) : ℂ)⁻¹) * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat, one_div]
  have back : hand l (Friedmann.burst Gl k (n₀ + Finsupp.single l 1) M K) = Friedmann.burst Gl k n₀ M K := by
    rw [Friedmann.burst, map_smul, map_sum, Friedmann.burst]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Friedmann.term, add_right_comm, ← put_only, ← hand_take, ← ContinuousLinearMap.mul_apply, Anyroom.hand_full, ContinuousLinearMap.one_apply, Friedmann.term]
  have free : adjoint (hand (W := W) l) * beside p = beside p * adjoint (hand l) := by
    rw [hand_take]; exact (beside_put p _).symm
  have z := (h.parted (κ := κ) (k := k) free n₀ n₀ M K).1
  rw [adjoint_inner_right] at z
  rw [cosmos_two, map_smul, map_smul, map_add, map_add, on_burst h.dips, no_burst h.rests, back, add_zero, inner_smul_left, inner_smul_right, ← mul_assoc, q, inner_add_left, z, zero_add, inner_self_eq_norm_sq_to_K, Friedmann.burst_one h.hl M K0]
  simp

omit [Countable κ] in
/-- **For the whole state the dipole of the atom is zero.** -/
theorem Stage.atom_rests [DecidableEq κ] (h : Stage R Gu Gl p A D B g C a e ω) (kl : k ≠ l) (M K : ℕ) : ⟪cosmos Gu Gl k l n₀ M K, beside (κ := κ) B (cosmos Gu Gl k l n₀ M K)⟫_ℂ = 0 := by
  have z := (h.parted (κ := κ) (k := k) (X := 1) (by rw [one_mul, mul_one]) n₀ n₀ M K).1
  rw [ContinuousLinearMap.one_apply] at z
  have o : ⟪Friedmann.burst Gl k (n₀ + Finsupp.single l 1) M K, Friedmann.burst Gl k n₀ M K⟫_ℂ = 0 := by
    rw [Friedmann.burst, Friedmann.burst, inner_smul_left, inner_smul_right, sum_inner, Finset.sum_eq_zero fun i _ => ?_, mul_zero, mul_zero]
    rw [inner_sum, Finset.sum_eq_zero fun j _ => ?_]
    rw [Friedmann.term, Friedmann.term, only_inner, only_at, if_neg fun e => ?_, inner_zero_right]
    have x := DFunLike.congr_fun e l
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne kl.symm, add_zero] at x
    exact Nat.succ_ne_self _ x
  rw [cosmos_two, map_smul, map_add, on_burst h.dips, no_burst h.rests, add_zero, inner_smul_left, inner_smul_right, inner_add_left, z, o, add_zero, mul_zero, mul_zero]

omit [CompleteSpace W] in
/-- If a state contains only patterns in which the strength of the wave `j` is nearly `ρ`, the strength is nearly `ρ` in this state. -/
theorem dim_near (v : Field κ W) (j : κ) (N : ℕ) {ρ δ : ℝ} (near : ∀ n, v n ≠ 0 → |root N (n j) - ρ| ≤ δ) : ‖dim j N v - (ρ : ℂ) • v‖ ≤ δ * ‖v‖ := by
  refine norm_le_at fun n => ?_
  rw [at_sub, dim_at, at_smul, ← sub_smul, norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  by_cases z : v n = 0
  · rw [z, norm_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (near n z) (norm_nonneg _)

omit [Countable κ] [CompleteSpace W] in
/-- The patterns that occur in the state. -/
theorem occurs (M K : ℕ) (n : κ →₀ ℕ) (h : cosmos Gu Gl k l n₀ M K n ≠ 0) : ∃ i < K, n = n₀ + Finsupp.single k i ∨ n = n₀ + Finsupp.single k i + Finsupp.single l 1 := by
  classical
  by_contra no
  push_neg at no
  refine h ?_
  rw [cosmos, at_smul, at_sum, Finset.sum_eq_zero fun i hi => ?_, smul_zero]
  obtain ⟨a, b⟩ := no i (Finset.mem_range.mp hi)
  rw [shared, at_smul, at_add, only_at, only_at, if_neg a, if_neg b, add_zero, smul_zero]

/-- The strengths of both waves are nearly sharp in the state. -/
theorem Stage.strengths (h : Stage R Gu Gl p A D B g C a e ω) (kl : k ≠ l) (M : ℕ) {K : ℕ} (K0 : K ≠ 0) (N : κ → ℕ) {δ : ℝ} (hδ : ∀ j, √(K / N j) ≤ δ) (j : κ) (hj : j = k ∨ j = l) : ‖dim j (N j) (cosmos Gu Gl k l n₀ M K) - (root (N j) (n₀ j) : ℂ) • cosmos Gu Gl k l n₀ M K‖ ≤ δ := by
  refine (dim_near _ j (N j) (δ := δ) fun n hn => ?_).trans (by rw [h.one M K0, mul_one])
  have small : ∀ b : ℕ, b ≤ K → |root (N j) (n₀ j + b) - root (N j) (n₀ j)| ≤ δ := fun b hb => (root_step _ _ _).trans ((Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast hb) (Nat.cast_nonneg _))).trans (hδ j))
  obtain ⟨i, iK, rfl | rfl⟩ := occurs M K n hn
  · rcases hj with rfl | rfl
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]; exact small i iK.le
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne kl.symm]; exact small 0 (Nat.zero_le _)
  · rcases hj with rfl | rfl
    · rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne kl, add_zero]; exact small i iK.le
    · rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne kl.symm, add_zero]; exact small 1 (Nat.pos_of_ne_zero K0)

omit [Countable κ] in
/-- If the part that swings points in the direction `z` as far as it can, the whole is `1 + z.re` times the part that does not swing. -/
theorem as_seen (A D : W →L[ℂ] W) (x : Field κ W) (z : ℂ) : |shown (D + (A + adjoint A)) x - shown D x * (1 + z.re)| ≤ ‖2 * ⟪x, beside (κ := κ) A x⟫_ℂ - z * (shown D x : ℂ)‖ := by
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  rw [shown_parts, Complex.sub_re, Complex.re_mul_ofReal]
  have e2 : (2 * ⟪x, beside (κ := κ) A x⟫_ℂ).re = 2 * (⟪x, beside (κ := κ) A x⟫_ℂ).re := by rw [Complex.mul_re]; simp
  rw [e2]
  congr 1
  ring

/-- **The size follows the wave `k` in every mixture that shows enough.** The histories are `x j`, and the wave `k` is at `z j` in them. -/
theorem Stage.size_follows (h : Stage R Gu Gl p A D B g C a e ω) {M K : ℕ} (K0 : K ≠ 0) (cap : M + K ≤ C) {J : Type*} [Fintype J] {x : J → Field κ W} {z : J → ℂ} (z1 : ∀ j, ‖z j‖ = 1) (one : ∑ j, ‖x j‖ ^ 2 = 1) {y ν E : ℝ} (y0 : 0 ≤ y) (ν0 : 0 ≤ ν) (hE : E = 2 * M + K + 1 / 2) (goes : ∑ j, ‖hand k (x j) - z j • x j‖ ^ 2 ≤ y ^ 2)
    (both : ‖∑ j, ⟪hand k (x j), beside A (x j)⟫_ℂ - ⟪hand k (cosmos Gu Gl k l n₀ M K), beside A (cosmos Gu Gl k l n₀ M K)⟫_ℂ‖ ≤ 2 * ν * ‖A‖) (alone : ‖∑ j, ⟪x j, beside D (x j)⟫_ℂ - ⟪cosmos Gu Gl k l n₀ M K, beside D (cosmos Gu Gl k l n₀ M K)⟫_ℂ‖ ≤ 2 * ν * ‖D‖) :
    |∑ j, shown D (x j) - E| ≤ 2 * ν * (2 * C + 3 / 2) ∧ ∑ j, ‖2 * ⟪x j, beside A (x j)⟫_ℂ - z j * (shown D (x j) : ℂ)‖ ≤ √(2 * (E + 2 * ν * (2 * C + 3 / 2)) * (2 * E / K + 2 * (2 * ν * (C + 2)) + 2 * (y * (C + 2)) + 2 * ν * (2 * C + 3 / 2))) := by
  have meanD : |∑ j, (⟪x j, beside D (x j)⟫_ℂ).re - E| ≤ 2 * ν * (2 * C + 3 / 2) := by
    have s := alone.trans (mul_le_mul_of_nonneg_left h.normD (by positivity))
    rw [h.size_mean K0 cap] at s
    have r := (Complex.abs_re_le_norm _).trans s
    rwa [Complex.sub_re, Complex.re_sum, Complex.ofReal_re, ← hE] at r
  refine ⟨meanD, ?_⟩
  exact locked (κ := κ) (lift h.leA) z1 one y0 h.normA goes (both.trans (mul_le_mul_of_nonneg_left h.normA (by positivity))) (F := E) (e := 2 * E / K) meanD (by rw [hE]; exact h.size_tied K0 cap)

/-- **The dipole follows the wave `l` in every mixture that shows enough.** -/
theorem Stage.dipole_follows (h : Stage R Gu Gl p A D B g C a e ω) {M K : ℕ} (K0 : K ≠ 0) {J : Type*} [Fintype J] {x : J → Field κ W} {z : J → ℂ} (z1 : ∀ j, ‖z j‖ = 1) (one : ∑ j, ‖x j‖ ^ 2 = 1) {y ν : ℝ} (y0 : 0 ≤ y) (ν0 : 0 ≤ ν) (goes : ∑ j, ‖hand l (x j) - z j • x j‖ ^ 2 ≤ y ^ 2)
    (both : ‖∑ j, ⟪hand l (x j), beside B (x j)⟫_ℂ - ⟪hand l (cosmos Gu Gl k l n₀ M K), beside B (cosmos Gu Gl k l n₀ M K)⟫_ℂ‖ ≤ 2 * ν * ‖B‖) :
    ∑ j, ‖2 * ⟪x j, beside B (x j)⟫_ℂ - z j * (‖x j‖ ^ 2 : ℝ)‖ ≤ √(2 * (1 + 2 * ν) * (0 + 2 * (2 * ν) + 2 * (y * 1) + 2 * ν)) := by
  have self : ∀ v : Field κ W, (⟪v, beside (κ := κ) (1 : W →L[ℂ] W) v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => by
    rw [show beside (κ := κ) (1 : W →L[ℂ] W) = 1 from Uneventful.beside_one, ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  have few : |∑ j, (⟪x j, beside (κ := κ) (1 : W →L[ℂ] W) (x j)⟫_ℂ).re - 1| ≤ 2 * ν := by
    rw [Finset.sum_congr rfl fun j _ => self (x j), one, sub_self, abs_zero]
    positivity
  have lock := locked (κ := κ) (lift h.leB) z1 one y0 h.normB goes (both.trans (mul_le_mul_of_nonneg_left h.normB (by positivity))) (F := 1) (e := 0) few (by rw [h.atom_tied M K0]; norm_num)
  rw [mul_one] at lock
  refine (Finset.sum_le_sum fun j _ => le_of_eq ?_).trans lock
  rw [self]

/-- **The histories of this state, with all errors.** `L` is a number of steps, `η` is at least every `√(1 / N j)`, and `√(K / N j) ≤ δ`. With `ν = 2 T G L η` the waves are sharp up to `y = 2 / √L + 2 ν`. The mean squared size of the state is `E = 2 M + K + 1 / 2`.

* `same`: taken together, the histories show what the state shows.
* `goes`: the waves `k` and `l` go on, each at its own frequency.
* `size`: in the history `j` the part `A` of the squared size has the largest possible value, half of `D`, and it points to the position of the wave `k` at this time. So the squared size is `D` times `1 + cos` (`as_seen`).
* `dipole`: in the history `j` the dipole of the atom is half of its position in the wave `l` at this time, times the chance of the history. An atom cannot have a larger dipole.
* `law`: size and atom obey Schrödinger's equation in the classical wave `l`. -/
theorem Stage.histories [DecidableEq κ] (h : Stage R Gu Gl p A D B g C a e ω) {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {N : κ → ℕ} (kl : k ≠ l) (two : f k = 2) (tune : f l = ω) {M K : ℕ} (K0 : K ≠ 0) (cap : M + K ≤ C) (hU : Evolves (law f R) U fun _ => glow (only_l g l) N {k, l}) (fits : energy f n₀ + e + ω + a * root (N l) (n₀ l + 1) = 2 * M)
    {L : ℕ} (hL : L ≠ 0) {η T : ℝ} (hη : ∀ j, √(1 / N j) ≤ η) (T0 : 0 ≤ T) {δ : ℝ} (hδ : ∀ j, √(K / N j) ≤ δ) {G ν y z E : ℝ} (hG : ‖g‖ ≤ G) (hν : ν = T * (G * (2 * (L * η)))) (hy : y = 2 / √L + 2 * ν) (hz : z = δ + L * η + 2 * ν) (hE : E = 2 * M + K + 1 / 2) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), (∀ j k, ‖w j k‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ X : W →L[ℂ] W, ‖∑ j, ⟪U t (χ j), beside X (U t (χ j))⟫_ℂ - ⟪cosmos Gu Gl k l n₀ M K, beside X (cosmos Gu Gl k l n₀ M K)⟫_ℂ‖ ≤ 2 * ν * ‖X‖) ∧
      (∀ i, i = k ∨ i = l → ∑ j, ‖hand i (U t (χ j)) - (w j i * turn (-f i * t)) • U t (χ j)‖ ^ 2 ≤ y ^ 2) ∧
      |∑ j, shown D (U t (χ j)) - E| ≤ 2 * ν * (2 * C + 3 / 2) ∧
      ∑ j, ‖2 * ⟪U t (χ j), beside A (U t (χ j))⟫_ℂ - w j k * turn (-2 * t) * (shown D (U t (χ j)) : ℂ)‖ ≤ √(2 * (E + 2 * ν * (2 * C + 3 / 2)) * (2 * E / K + 2 * (2 * ν * (C + 2)) + 2 * (y * (C + 2)) + 2 * ν * (2 * C + 3 / 2))) ∧
      ∑ j, ‖2 * ⟪U t (χ j), beside B (U t (χ j))⟫_ℂ - w j l * turn (-ω * t) * (‖χ j‖ ^ 2 : ℝ)‖ ≤ √(2 * (1 + 2 * ν) * (0 + 2 * (2 * ν) + 2 * (y * 1) + 2 * ν)) ∧
      ∀ m : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (m j) (drive (only_l g l) (fun k => -f k) {k, l} fun i => root (N i) (n₀ i) * w j i)) → ∑ j, ‖U t (χ j) - law f (m j) t (χ j)‖ ^ 2 ≤ (t * (2 * G * (y + z))) ^ 2 := by
  have n0 : 0 ≤ η := (Real.sqrt_nonneg _).trans (hη k)
  have d0 : 0 ≤ δ := (Real.sqrt_nonneg _).trans (hδ k)
  have G0 : 0 ≤ G := (norm_nonneg _).trans hG
  have ν0 : 0 ≤ ν := by rw [hν]; positivity
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have sumG : ∑ j ∈ {k, l}, ‖only_l g l j‖ ≤ G := by rw [Finset.sum_pair kl, only_l, only_l, if_neg kl, if_pos rfl, norm_zero, zero_add]; exact hG
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := sharp_light (only_l g l) N {k, l} hU (h.one (k := k) (l := l) (n₀ := n₀) M K0) (fun t => ⟨1, by rw [one_smul]; exact h.still kl two tune hU fits K t⟩) hL (fun j _ => hη j) n0 T0 (ρ := fun j => root (N j) (n₀ j)) (fun j => abs_le.mpr ⟨by linarith [root_nonneg (N j) (n₀ j)], root_le_one _ _⟩) d0 (fun j hj => h.strengths kl M K0 N hδ j (by simpa using hj)) sumG hν hy hz
  refine ⟨J, i, χ, w, w1, sum, fun t t0 tT => ?_⟩
  obtain ⟨goes, -, shows, force⟩ := all t t0 tT
  have len : ∑ j, ‖U t (χ j)‖ ^ 2 = 1 := by simpa only [LinearIsometryEquiv.norm_map] using sum
  -- what a hand and a quantity of the rest show together
  have both : ∀ (X : W →L[ℂ] W) (r : κ), ‖∑ j, ⟪hand r (U t (χ j)), beside X (U t (χ j))⟫_ℂ - ⟪hand r (cosmos Gu Gl k l n₀ M K), beside X (cosmos Gu Gl k l n₀ M K)⟫_ℂ‖ ≤ 2 * ν * ‖X‖ := fun X r => by
    have s := shows (adjoint (hand (W := W) r) * beside X) fun i _ => by
      rw [hand_take, hand_take, mul_assoc, (beside_put X _).eq, ← mul_assoc, (put_com _ _).eq, mul_assoc]
    simp only [ContinuousLinearMap.mul_apply, adjoint_inner_right] at s
    refine s.trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (by positivity))
    rw [LinearIsometryEquiv.norm_map]
    exact (mul_le_mul (Counters.hand_less r) (beside_norm X) (beside (κ := κ) X).opNorm_nonneg zero_le_one).trans_eq (one_mul _)
  have alone : ∀ X : W →L[ℂ] W, ‖∑ j, ⟪U t (χ j), beside X (U t (χ j))⟫_ℂ - ⟪cosmos Gu Gl k l n₀ M K, beside X (cosmos Gu Gl k l n₀ M K)⟫_ℂ‖ ≤ 2 * ν * ‖X‖ := fun X =>
    (shows (beside X) fun i _ => by rw [hand_take]; exact (beside_put X _).eq).trans (mul_le_mul_of_nonneg_left (beside_norm X) (by positivity))
  have turned : ∀ j (i : κ) t, ‖w j i * turn (-f i * t)‖ = 1 := fun j i t => by rw [norm_mul, w1, turn_norm, one_mul]
  obtain ⟨s1, s2⟩ := h.size_follows (κ := κ) K0 cap (fun j => turned j k t) len y0 ν0 hE (goes k (by simp)) (both A k) (alone D)
  have s3 := h.dipole_follows (κ := κ) K0 (fun j => turned j l t) len y0 ν0 (goes l (by simp)) (both B l)
  simp only [LinearIsometryEquiv.norm_map, tune] at s3
  rw [two] at s2
  exact ⟨alone, fun i hi => goes i (by simpa using hi), s1, s2, s3, force⟩

end state

#print axioms beside_nonneg
#print axioms straight
#print axioms lift
#print axioms locked
#print axioms grow_parts
#print axioms stay_parts
#print axioms size_le
#print axioms cosmos_two
#print axioms on_burst
#print axioms no_burst
#print axioms Stage.parted
#print axioms Stage.halves
#print axioms Stage.one
#print axioms glow_pair
#print axioms Stage.still
#print axioms alike
#print axioms Stage.free
#print axioms Stage.size_tied
#print axioms Stage.size_mean
#print axioms Stage.atom_tied
#print axioms Stage.atom_rests
#print axioms dim_near
#print axioms occurs
#print axioms Stage.strengths
#print axioms as_seen
#print axioms Stage.size_follows
#print axioms Stage.dipole_follows
#print axioms Stage.histories
end Onestate
