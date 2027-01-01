import Spinstates
import Nearnumber

/- **Matter and one wave have states that never change, near every number of quanta.** `Onewave.there_are` gives states whose number of quanta lies between two bounds that nobody can choose. Here the number is chosen: for every whole number `N` there is a state with one exact energy near `f N` (`there_is`). First only the numbers of quanta up to a largest one are allowed. Then there are finitely many levels in all, and `Spinstates.near_value` finds an exact energy near `f N` (`cut`). Nothing escapes to large numbers of quanta (`falls`), so a part of these states has a limit if the largest number grows, and the limit solves the equation for all numbers of quanta and has the length one. -/
namespace Anystrength
open ContinuousLinearMap Nearnumber Filter Topology
open scoped InnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- What the wave and the matter do to each other. -/
noncomputable def acted (h d : W →L[ℂ] W) (φ : ℕ → W) (n : ℕ) : W := h (φ n) + ((√(n : ℝ) : ℂ) • d (φ (n - 1)) + (√((n : ℝ) + 1) : ℂ) • d (φ (n + 1)))

/-- What the energy makes of the part `j` of a state at the number `i` of quanta. -/
noncomputable def kernel (f : ℝ) (h d : W →L[ℂ] W) (i j : ℕ) : W →L[ℂ] W := (if j = i then ((f * i : ℝ) : ℂ) • (1 : W →L[ℂ] W) + h else 0) + (if j + 1 = i then (√(i : ℝ) : ℂ) • d else 0) + (if j = i + 1 then (√((i : ℝ) + 1) : ℂ) • d else 0)

theorem kernel_sym {f : ℝ} {h d : W →L[ℂ] W} (self : ∀ v w, ⟪h v, w⟫_ℂ = ⟪v, h w⟫_ℂ) (sym : ∀ v w, ⟪d v, w⟫_ℂ = ⟪v, d w⟫_ℂ) (i j : ℕ) (v w : W) : ⟪kernel f h d i j v, w⟫_ℂ = ⟪v, kernel f h d j i w⟫_ℂ := by
  unfold kernel
  by_cases h1 : j = i
  · subst h1
    have a : ¬ j + 1 = j := by omega
    have b : ¬ j = j + 1 := by omega
    simp only [if_true, if_neg a, if_neg b, add_zero, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, self]
  have h1' : ¬ i = j := fun e => h1 e.symm
  by_cases h2 : j + 1 = i
  · subst h2
    have a : ¬ j = j + 1 + 1 := by omega
    have b : ¬ j + 1 + 1 = j := by omega
    rw [if_neg h1, if_pos rfl, if_neg a, if_neg h1', if_neg b, if_pos rfl]
    simp only [zero_add, add_zero, ContinuousLinearMap.smul_apply]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, sym]
    push_cast
    rfl
  have h2' : ¬ i = j + 1 := fun e => h2 e.symm
  by_cases h3 : j = i + 1
  · subst h3
    rw [if_neg h1, if_neg h2, if_pos rfl, if_neg h1', if_pos rfl, if_neg h2']
    simp only [zero_add, add_zero, ContinuousLinearMap.smul_apply]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, sym]
    push_cast
    rfl
  · have c : ¬ i + 1 = j := fun e => h3 e.symm
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h1', if_neg c, if_neg h2']
    simp

/-- The allowed numbers of quanta. -/
abbrev Few (M : ℕ) : Type := {n : ℕ // n ∈ Finset.range (M + 1)}

/-- A state with the allowed numbers of quanta, written for all of them. -/
noncomputable def wide {M : ℕ} (x : PiLp 2 fun _ : Few M => W) (n : ℕ) : W := if hn : n ∈ Finset.range (M + 1) then x ⟨n, hn⟩ else 0

theorem pick {M : ℕ} (x : PiLp 2 fun _ : Few M => W) (B : W →L[ℂ] W) (m : ℕ) : ∑ j : Few M, (if (j : ℕ) = m then B else 0) (x j) = B (wide x m) := by
  unfold wide
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro j _ ne
      rw [if_neg fun e => ne (Subtype.ext e), ContinuousLinearMap.zero_apply]
    · intro no
      exact absurd (Finset.mem_univ _) no
  · rw [map_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    have ne : ¬ (j : ℕ) = m := fun e => hm (by rw [← e]; exact j.2)
    rw [if_neg ne, ContinuousLinearMap.zero_apply]

/-- The energy, if only the allowed numbers of quanta count. -/
noncomputable def whole (f : ℝ) (h d : W →L[ℂ] W) (M : ℕ) : (PiLp 2 fun _ : Few M => W) →ₗ[ℂ] PiLp 2 fun _ : Few M => W where
  toFun x := WithLp.toLp 2 fun i => ∑ j : Few M, kernel f h d i j (x j)
  map_add' x y := PiLp.ext fun i => by
    show ∑ j : Few M, kernel f h d i j ((x + y) j) = ∑ j : Few M, kernel f h d i j (x j) + ∑ j : Few M, kernel f h d i j (y j)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [PiLp.add_apply, map_add]
  map_smul' c x := PiLp.ext fun i => by
    show ∑ j : Few M, kernel f h d i j ((c • x) j) = c • ∑ j : Few M, kernel f h d i j (x j)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [PiLp.smul_apply, map_smul]

theorem whole_at (f : ℝ) (h d : W →L[ℂ] W) (M : ℕ) (x : PiLp 2 fun _ : Few M => W) (i : Few M) : whole f h d M x i = ((f * (i : ℕ) : ℝ) : ℂ) • wide x i + acted h d (wide x) i := by
  show ∑ j : Few M, kernel f h d i j (x j) = _
  simp only [kernel, ContinuousLinearMap.add_apply, Finset.sum_add_distrib]
  have low : ∑ j : Few M, (if (j : ℕ) + 1 = i then (√((i : ℕ) : ℝ) : ℂ) • d else 0) (x j) = (√((i : ℕ) : ℝ) : ℂ) • d (wide x ((i : ℕ) - 1)) := by
    by_cases i0 : (i : ℕ) = 0
    · have z : (√((i : ℕ) : ℝ) : ℂ) = 0 := by rw [i0, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero]
      simp only [z, zero_smul, ite_self, ContinuousLinearMap.zero_apply, Finset.sum_const_zero]
    · have same : ∀ j : Few M, ((j : ℕ) + 1 = i) ↔ ((j : ℕ) = (i : ℕ) - 1) := fun j => by omega
      simp only [same]
      rw [pick, ContinuousLinearMap.smul_apply]
  rw [low, pick, pick, acted, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
  abel

theorem whole_sym {f : ℝ} {h d : W →L[ℂ] W} (self : ∀ v w, ⟪h v, w⟫_ℂ = ⟪v, h w⟫_ℂ) (sym : ∀ v w, ⟪d v, w⟫_ℂ = ⟪v, d w⟫_ℂ) (M : ℕ) : (whole f h d M).IsSymmetric := fun x y => by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  show ∑ i : Few M, ⟪∑ j : Few M, kernel f h d i j (x j), y i⟫_ℂ = ∑ i : Few M, ⟪x i, ∑ j : Few M, kernel f h d i j (y j)⟫_ℂ
  simp only [sum_inner, inner_sum, kernel_sym self sym]
  exact Finset.sum_comm

omit [InnerProductSpace ℂ W] in
theorem wide_size {M : ℕ} (x : PiLp 2 fun _ : Few M => W) : ∑ n ∈ Finset.range (M + 1), ‖wide x n‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun n _ => by rw [wide, dif_pos n.2]

/-- **With a largest number `M` of quanta there is an exact energy near `f N`.** -/
theorem cut [FiniteDimensional ℂ W] [Nontrivial W] (f : ℝ) {h d : W →L[ℂ] W} (self : ∀ v w, ⟪h v, w⟫_ℂ = ⟪v, h w⟫_ℂ) (sym : ∀ v w, ⟪d v, w⟫_ℂ = ⟪v, d w⟫_ℂ) {N M : ℕ} (le : N ≤ M) :
    ∃ (E : ℝ) (φ : ℕ → W), |E - f * N| ≤ ‖h‖ + 2 * ‖d‖ * √((N : ℝ) + 1) ∧ ∑ n ∈ Finset.range (M + 1), ‖φ n‖ ^ 2 = 1 ∧ (∀ n ∉ Finset.range (M + 1), φ n = 0) ∧ ∀ n ∈ Finset.range (M + 1), ((E - f * n : ℝ) : ℂ) • φ n = acted h d φ n := by
  classical
  obtain ⟨w, w1⟩ := exists_norm_eq W (zero_le_one : (0 : ℝ) ≤ 1)
  have mem : N ∈ Finset.range (M + 1) := by rw [Finset.mem_range]; omega
  set x : PiLp 2 fun _ : Few M => W := WithLp.toLp 2 fun j => if (j : ℕ) = N then w else 0 with hx
  have xw : ∀ n : ℕ, wide x n = if n = N then w else 0 := fun n => by
    unfold wide
    split_ifs with h1 h2 h2
    · show (if (n : ℕ) = N then w else 0) = w
      rw [if_pos h2]
    · show (if (n : ℕ) = N then w else 0) = 0
      rw [if_neg h2]
    · exact absurd (h2 ▸ mem) h1
    · rfl
  have x1 : ‖x‖ = 1 := by
    have k := wide_size x
    have t : ∀ n : ℕ, ‖wide x n‖ ^ 2 = if n = N then 1 else 0 := fun n => by
      rw [xw]
      split_ifs
      · rw [w1, one_pow]
      · rw [norm_zero, zero_pow two_ne_zero]
    simp only [t, Finset.sum_ite_eq', if_pos mem] at k
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [← k, one_pow])
  set u := (√((N : ℝ) + 1) : ℂ) • d w with hu
  set l := (√(N : ℝ) : ℂ) • d w with hl
  have parts : whole f h d M x - ((f * N : ℝ) : ℂ) • x = WithLp.toLp 2 (fun j : Few M => if (j : ℕ) = N then h w else 0) + WithLp.toLp 2 (fun j : Few M => if (j : ℕ) = N + 1 then u else 0) + WithLp.toLp 2 (fun j : Few M => if (j : ℕ) + 1 = N then l else 0) := PiLp.ext fun i => by
    rw [PiLp.sub_apply, PiLp.smul_apply, whole_at, acted, xw, xw, xw]
    show ((f * (i : ℕ) : ℝ) : ℂ) • (if (i : ℕ) = N then w else 0) + (h (if (i : ℕ) = N then w else 0) + ((√((i : ℕ) : ℝ) : ℂ) • d (if (i : ℕ) - 1 = N then w else 0) + (√(((i : ℕ) : ℝ) + 1) : ℂ) • d (if (i : ℕ) + 1 = N then w else 0))) - ((f * N : ℝ) : ℂ) • (if (i : ℕ) = N then w else 0) = (if (i : ℕ) = N then h w else 0) + (if (i : ℕ) = N + 1 then u else 0) + (if (i : ℕ) + 1 = N then l else 0)
    have a : (√((i : ℕ) : ℝ) : ℂ) • d (if (i : ℕ) - 1 = N then w else 0) = if (i : ℕ) = N + 1 then u else 0 := by
      by_cases c : (i : ℕ) = N + 1
      · rw [if_pos c, if_pos (by omega), c, hu]
        push_cast
        rfl
      · rw [if_neg c]
        by_cases c' : (i : ℕ) - 1 = N
        · have z : (i : ℕ) = 0 := by omega
          rw [z, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_smul]
        · rw [if_neg c', map_zero, smul_zero]
    have b : (√(((i : ℕ) : ℝ) + 1) : ℂ) • d (if (i : ℕ) + 1 = N then w else 0) = if (i : ℕ) + 1 = N then l else 0 := by
      by_cases c : (i : ℕ) + 1 = N
      · rw [if_pos c, if_pos c, hl, ← c]
        push_cast
        rfl
      · rw [if_neg c, if_neg c, map_zero, smul_zero]
    rw [a, b, apply_ite h, map_zero]
    by_cases c : (i : ℕ) = N
    · simp only [c, if_true]
      abel
    · simp only [if_neg c, smul_zero]
      abel
  have one : ∀ (p : ℕ → Prop) [DecidablePred p] (v : W), (∀ a b, p a → p b → a = b) → ‖(WithLp.toLp 2 (fun j : Few M => if p j then v else 0) : PiLp 2 fun _ : Few M => W)‖ ≤ ‖v‖ := fun p _ v single => by
    refine le_of_sq_le_sq ?_ (norm_nonneg v)
    rw [PiLp.norm_sq_eq_of_L2]
    have t : ∀ j : Few M, ‖(WithLp.toLp 2 (fun j : Few M => if p j then v else 0) : PiLp 2 fun _ : Few M => W) j‖ ^ 2 = if p j then ‖v‖ ^ 2 else 0 := fun j => by
      show ‖if p j then v else 0‖ ^ 2 = _
      split_ifs
      · rfl
      · rw [norm_zero, zero_pow two_ne_zero]
    rw [Finset.sum_congr rfl fun j _ => t j]
    by_cases some : ∃ j : Few M, p j
    · obtain ⟨j, hj⟩ := some
      rw [Finset.sum_eq_single j (fun i _ ne => if_neg fun hi => ne (Subtype.ext (single _ _ hi hj))) fun no => absurd (Finset.mem_univ _) no, if_pos hj]
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun hj => some ⟨j, hj⟩]
      exact sq_nonneg _
  have size : ∀ {r : ℝ}, 0 ≤ r → r ≤ (N : ℝ) + 1 → ‖(√r : ℂ) • d w‖ ≤ ‖d‖ * √((N : ℝ) + 1) := fun {r} _ le => by
    have b := d.le_opNorm w
    rw [w1, mul_one] at b
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    exact mul_le_mul b (Real.sqrt_le_sqrt le) (Real.sqrt_nonneg _) (norm_nonneg _)
  have small : ‖whole f h d M x - ((f * N : ℝ) : ℂ) • x‖ ≤ ‖h‖ + 2 * ‖d‖ * √((N : ℝ) + 1) := by
    have a := h.le_opNorm w
    rw [w1, mul_one] at a
    have b := size (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1) le_rfl
    have c := size (Nat.cast_nonneg N) (by linarith : (N : ℝ) ≤ (N : ℝ) + 1)
    rw [parts]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((one (· = N) _ fun _ _ a b => a.trans b.symm).trans a) ((one (· = N + 1) _ fun _ _ a b => a.trans b.symm).trans b))) ((one (· + 1 = N) _ fun _ _ a b => by omega).trans c)).trans (le_of_eq (by ring)))
  obtain ⟨E, u, u1, eq, near⟩ := Spinstates.near_value (whole_sym self sym M) x1 small
  refine ⟨E, wide u, near, by rw [wide_size, u1, one_pow], fun n hn => by rw [wide, dif_neg hn], fun n hn => ?_⟩
  have k := whole_at f h d M u ⟨n, hn⟩
  rw [eq, PiLp.smul_apply] at k
  have k' : (E : ℂ) • wide u n = ((f * n : ℝ) : ℂ) • wide u n + acted h d (wide u) n := by rw [← k, wide, dif_pos hn]
  rw [Complex.ofReal_sub, sub_smul, k', add_sub_cancel_left]

/-- **Nothing escapes to large numbers of quanta.** The constant does not depend on the largest allowed number. -/
theorem falls {f D G B : ℝ} (f0 : 0 < f) (D0 : 0 ≤ D) (G0 : 0 ≤ G) (B0 : 0 ≤ B) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h d : W →L[ℂ] W) (E : ℝ) (φ : ℕ → W), ‖h‖ ≤ D → ‖d‖ ≤ G → |E| ≤ B → (∀ n, ‖φ n‖ ≤ 1) → (∀ n, φ n = 0 ∨ ((E - f * n : ℝ) : ℂ) • φ n = acted h d φ n) → ∀ n, ‖φ n‖ * √((n : ℝ) + 1) ^ k ≤ C := by
  induction k with
  | zero => exact ⟨1, zero_le_one, fun h d E φ _ _ _ short _ n => by rw [pow_zero, mul_one]; exact short n⟩
  | succ k ih =>
    obtain ⟨C, C0, hC⟩ := ih
    refine ⟨C * ((B + D + f) + 2 * 2 ^ k * G) / f, by positivity, fun h d E φ hD hG hB short rule n => ?_⟩
    have c := hC h d E φ hD hG hB short rule
    set w := √((n : ℝ) + 1) with hw
    have w1 : 1 ≤ w := Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have w0 : 0 < w := by linarith
    have ww : w ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    rcases rule n with zero | rule
    · rw [zero, norm_zero, zero_mul]
      positivity
    have near : ∀ m : ℕ, (n : ℝ) + 1 ≤ 4 * ((m : ℝ) + 1) → ‖φ m‖ * w ^ k ≤ 2 ^ k * C := fun m le => by
      have le' : w ≤ 2 * √((m : ℝ) + 1) := by
        have e : 2 * √((m : ℝ) + 1) = √(4 * ((m : ℝ) + 1)) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        rw [e]
        exact Real.sqrt_le_sqrt le
      have a := pow_le_pow_left₀ w0.le le' k
      have b := mul_le_mul_of_nonneg_left a (norm_nonneg (φ m))
      have d := mul_le_mul_of_nonneg_left (c m) (by positivity : (0 : ℝ) ≤ 2 ^ k)
      rw [mul_pow] at b
      linarith
    have n1 := near (n - 1) (by
      have : (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ n - 1 + 1)
      linarith [Nat.cast_nonneg (α := ℝ) (n - 1)])
    have n2 := near (n + 1) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
    have t : f * w ^ 2 * ‖φ n‖ ≤ (B + D + f) * ‖φ n‖ + G * w * (‖φ (n - 1)‖ + ‖φ (n + 1)‖) := by
      have e : ((f * n : ℝ) : ℂ) • φ n = (E : ℂ) • φ n - acted h d φ n := by
        rw [← rule]
        push_cast
        module
      have k := congrArg norm e
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at k
      have h1 := (h.le_opNorm (φ n)).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
      have hd : ∀ (r : ℝ) (v : W), √r ≤ w → ‖(√r : ℂ) • d v‖ ≤ G * w * ‖v‖ := fun r v le => by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have a := (d.le_opNorm v).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
        have b := mul_le_mul le a (norm_nonneg _) w0.le
        linarith
      have h2 := hd n (φ (n - 1)) (Real.sqrt_le_sqrt (by linarith))
      have h3 := hd (n + 1) (φ (n + 1)) le_rfl
      have h4 : ‖(E : ℂ) • φ n‖ ≤ B * ‖φ n‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)
      have h5 : ‖acted h d φ n‖ ≤ D * ‖φ n‖ + (G * w * ‖φ (n - 1)‖ + G * w * ‖φ (n + 1)‖) := (norm_add_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans (add_le_add h2 h3)))
      have h6 := (norm_sub_le ((E : ℂ) • φ n) (acted h d φ n)).trans (add_le_add h4 h5)
      rw [← k] at h6
      rw [ww]
      linarith
    have t2 := mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ w ^ k)
    have p1 : (B + D + f) * (‖φ n‖ * w ^ k) ≤ (B + D + f) * C * w := by
      have := mul_le_mul_of_nonneg_left (c n) (by positivity : 0 ≤ B + D + f)
      have := mul_le_mul_of_nonneg_left w1 (by positivity : 0 ≤ (B + D + f) * C)
      linarith
    have p2 := mul_le_mul_of_nonneg_left (add_le_add n1 n2) (by positivity : 0 ≤ G * w)
    rw [le_div_iff₀ f0]
    refine le_of_mul_le_mul_right ?_ w0
    calc ‖φ n‖ * w ^ (k + 1) * f * w = f * w ^ 2 * ‖φ n‖ * w ^ k := by ring
      _ ≤ _ := t2
      _ = (B + D + f) * (‖φ n‖ * w ^ k) + G * w * (‖φ (n - 1)‖ * w ^ k + ‖φ (n + 1)‖ * w ^ k) := by ring
      _ ≤ (B + D + f) * C * w + G * w * (2 ^ k * C + 2 ^ k * C) := add_le_add p1 p2
      _ = _ := by ring

/-- **There is a state that never changes near every number of quanta.** Nothing is cut off. -/
theorem there_is [FiniteDimensional ℂ W] [Nontrivial W] [CompleteSpace W] {f : ℝ} (f0 : 0 < f) {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (N : ℕ) :
    ∃ (E : ℝ) (φ : ℕ → W), |E - f * N| ≤ ‖h‖ + 2 * ‖d‖ * √((N : ℝ) + 1) ∧ Still f h d E φ := by
  classical
  haveI := FiniteDimensional.proper ℂ W
  have self' : ∀ v w, ⟪h v, w⟫_ℂ = ⟪v, h w⟫_ℂ := fun v w => by rw [← adjoint_inner_right, self]
  have sym' : ∀ v w, ⟪d v, w⟫_ℂ = ⟪v, d w⟫_ℂ := fun v w => by rw [← adjoint_inner_right, sym]
  choose E φ near one out rule using fun M : ℕ => cut f self' sym' (Nat.le_add_right N M)
  set v := ‖h‖ + 2 * ‖d‖ * √((N : ℝ) + 1) with hv
  have v0 : 0 ≤ v := by positivity
  have below : ∀ M (T : Finset ℕ), ∑ n ∈ T, ‖φ M n‖ ^ 2 ≤ 1 := fun M T => by
    have k : ∑ n ∈ Finset.range (N + M + 1), ‖φ M n‖ ^ 2 = ∑ n ∈ T ∪ Finset.range (N + M + 1), ‖φ M n‖ ^ 2 := Finset.sum_subset Finset.subset_union_right fun n _ no => by rw [out M n no, norm_zero, zero_pow two_ne_zero]
    rw [← one M, k]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => sq_nonneg _
  have short : ∀ M n, ‖φ M n‖ ≤ 1 := fun M n => by
    have := below M {n}
    rw [Finset.sum_singleton] at this
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp this
  have hB : ∀ M, |E M| ≤ f * N + v := fun M => by
    have a := abs_le.mp (near M)
    have b : 0 ≤ f * N := by positivity
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨C, C0, hC⟩ := falls (W := W) f0 (norm_nonneg h) (norm_nonneg d) (by positivity : 0 ≤ f * N + v) 2
  have far : ∀ M n, ‖φ M n‖ * ((n : ℝ) + 1) ≤ C := fun M n => by
    have k := hC h d (E M) (φ M) le_rfl le_rfl (hB M) (short M) (fun n => by
      by_cases hn : n ∈ Finset.range (N + M + 1)
      · exact Or.inr (rule M n hn)
      · exact Or.inl (out M n hn)) n
    rwa [Real.sq_sqrt (by positivity)] at k
  have comp : IsCompact ((Set.univ.pi fun _ : ℕ => Metric.closedBall (0 : W) 1) ×ˢ Metric.closedBall (f * N) v) := (isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨⟨φ', E'⟩, mem, s, mono, lim⟩ := comp.tendsto_subseq (x := fun M => (φ M, E M)) fun M => ⟨fun n _ => mem_closedBall_zero_iff.mpr (short M n), by rw [mem_closedBall_iff_norm, Real.norm_eq_abs]; exact near M⟩
  have l1 : ∀ n, Tendsto (fun k => φ (s k) n) atTop (𝓝 (φ' n)) := fun n => ((continuous_apply n).tendsto _).comp ((continuous_fst.tendsto _).comp lim)
  have l2 : Tendsto (fun k => E (s k)) atTop (𝓝 E') := (continuous_snd.tendsto _).comp lim
  have part : ∀ T : Finset ℕ, Tendsto (fun k => ∑ n ∈ T, ‖φ (s k) n‖ ^ 2) atTop (𝓝 (∑ n ∈ T, ‖φ' n‖ ^ 2)) := fun T => tendsto_finset_sum _ fun n _ => (l1 n).norm.pow 2
  refine ⟨E', φ', ?_, ⟨?_, fun n => ?_⟩⟩
  · have := mem.2
    rwa [mem_closedBall_iff_norm, Real.norm_eq_abs] at this
  · refine hasSum_of_isLUB_of_nonneg _ (fun _ => sq_nonneg _) ⟨?_, fun u hu => ?_⟩
    · rintro _ ⟨T, rfl⟩
      exact le_of_tendsto' (part T) fun k => below (s k) T
    · refine le_of_forall_pos_le_add fun ε ε0 => ?_
      obtain ⟨S, S0, add⟩ := squares_add
      have sum : Summable fun n : ℕ => C ^ 2 * (away 0 n ^ 2)⁻¹ := (summable_of_sum_le (fun n => by positivity) (add 0)).mul_left _
      obtain ⟨F, hF⟩ := summable_iff_vanishing_norm.mp sum ε ε0
      have each : ∀ k, 1 - ε ≤ ∑ n ∈ F, ‖φ (s k) n‖ ^ 2 := fun k => by
        set I := Finset.range (N + s k + 1) with hI
        have t := hF (I \ F) Finset.sdiff_disjoint
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun n _ => by positivity)] at t
        have small : ∑ n ∈ I \ F, ‖φ (s k) n‖ ^ 2 ≤ ∑ n ∈ I \ F, C ^ 2 * (away 0 n ^ 2)⁻¹ := Finset.sum_le_sum fun n _ => by
          have e : away 0 n = (n : ℝ) + 1 := by rw [away, sub_zero, abs_of_nonneg (Nat.cast_nonneg n), add_comm]
          rw [e, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (far (s k) n) 2
        have cover : ∑ n ∈ I, ‖φ (s k) n‖ ^ 2 ≤ ∑ n ∈ F ∪ I \ F, ‖φ (s k) n‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (by intro n hn; simp [hn]) fun _ _ _ => sq_nonneg _
        rw [Finset.sum_union Finset.disjoint_sdiff, one (s k)] at cover
        linarith
      have := ge_of_tendsto' (part F) each
      have := hu ⟨F, rfl⟩
      simp only at this
      linarith
  · have left : Tendsto (fun k => ((E (s k) - f * n : ℝ) : ℂ) • φ (s k) n) atTop (𝓝 (((E' - f * n : ℝ) : ℂ) • φ' n)) := ((Complex.continuous_ofReal.tendsto _).comp (l2.sub_const _)).smul (l1 n)
    have right : Tendsto (fun k => acted h d (φ (s k)) n) atTop (𝓝 (acted h d φ' n)) := ((h.continuous.tendsto _).comp (l1 n)).add ((((d.continuous.tendsto _).comp (l1 (n - 1))).const_smul _).add (((d.continuous.tendsto _).comp (l1 (n + 1))).const_smul _))
    have same : ((E' - f * n : ℝ) : ℂ) • φ' n = acted h d φ' n := by
      refine tendsto_nhds_unique_of_eventuallyEq left right ?_
      filter_upwards [eventually_ge_atTop n] with k hk
      refine rule (s k) n ?_
      have := mono.id_le k
      simp only [id] at this
      rw [Finset.mem_range]
      omega
    rw [same, acted, sym, add_sub_cancel_left]

theorem root_near {N x : ℝ} (N0 : 0 < N) (x0 : 0 ≤ x) {y : ℝ} (near : |x - N| ≤ y) : |√x - √N| ≤ y / √N := by
  have r0 : 0 < √N := Real.sqrt_pos.mpr N0
  rw [le_div_iff₀ r0]
  refine le_trans ?_ near
  have e : x - N = (√x - √N) * (√x + √N) := by nlinarith [Real.mul_self_sqrt x0, Real.mul_self_sqrt N0.le]
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left (le_trans (by linarith [Real.sqrt_nonneg x]) (le_abs_self _)) (abs_nonneg _)

/-- **Light of any chosen strength.** `l` is the strength of a single quantum. The field of the wave has the strength `2 l √(E / f)`. For every `σ` and every small enough `l` there is a state that never changes, in which this strength is as near to `2 σ` as one likes. -/
theorem any_strength [FiniteDimensional ℂ W] [Nontrivial W] [CompleteSpace W] {f : ℝ} (f0 : 0 < f) {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) {σ δ : ℝ} (σ0 : 0 < σ) (δ0 : 0 < δ) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (E : ℝ) (φ : ℕ → W), Still f h ((l : ℂ) • d) E φ ∧ |l * √(E / f) - σ| ≤ δ := by
  set H := 1 + (‖h‖ + 2 * ‖d‖ * (σ + 2)) / f with hH
  have H0 : 0 < H := by positivity
  refine ⟨min 1 (min (δ * σ / H) (σ ^ 2 / H)), by positivity, fun l l0 le => ?_⟩
  have l1 : l ≤ 1 := le.trans (min_le_left _ _)
  have a1 : l * H ≤ δ * σ := (le_div_iff₀ H0).mp (le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have a2 : l * H ≤ σ ^ 2 := (le_div_iff₀ H0).mp (le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ll : l ^ 2 * H ≤ l * H := mul_le_mul_of_nonneg_right (by nlinarith) H0.le
  have sym' : adjoint ((l : ℂ) • d) = (l : ℂ) • d := by rw [LinearIsometryEquiv.map_smulₛₗ, sym, Complex.conj_ofReal]
  set N := ⌈(σ / l) ^ 2⌉₊ with hN
  have n1 := Nat.le_ceil ((σ / l) ^ 2)
  have n2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (σ / l) ^ 2)).le
  rw [← hN] at n1 n2
  have e : l ^ 2 * (σ / l) ^ 2 = σ ^ 2 := by field_simp
  have b1 : σ ^ 2 ≤ l ^ 2 * N := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left n1 (sq_nonneg l)
  have b2 : l ^ 2 * N ≤ σ ^ 2 + l ^ 2 := by
    have := mul_le_mul_of_nonneg_left n2 (sq_nonneg l)
    rw [mul_add, e, mul_one] at this
    exact this
  obtain ⟨E, φ, near, st⟩ := there_is f0 self sym' N
  refine ⟨E, φ, st, ?_⟩
  have strong : l * √((N : ℝ) + 1) ≤ σ + 2 := by
    have k : l * √((N : ℝ) + 1) = √(l ^ 2 * ((N : ℝ) + 1)) := by rw [Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq l0.le]
    rw [k]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg l0.le] at near
  have near' : |E - f * N| ≤ ‖h‖ + 2 * ‖d‖ * (σ + 2) := by
    have := mul_le_mul_of_nonneg_left strong (norm_nonneg d)
    linarith
  have c : |l ^ 2 * (E / f) - σ ^ 2| ≤ l ^ 2 * H := by
    have q : E / f = N + (E - f * N) / f := by field_simp; ring
    have r : |(E - f * N) / f| ≤ (‖h‖ + 2 * ‖d‖ * (σ + 2)) / f := by
      rw [abs_div, abs_of_pos f0]
      exact div_le_div_of_nonneg_right near' f0.le
    have r' := abs_le.mp r
    have s1 := mul_le_mul_of_nonneg_left r'.1 (sq_nonneg l)
    have s2 := mul_le_mul_of_nonneg_left r'.2 (sq_nonneg l)
    rw [q, hH, abs_le]
    constructor <;> nlinarith
  have x0 : 0 ≤ l ^ 2 * (E / f) := by
    have := (abs_le.mp c).1
    linarith
  have k := root_near (by positivity : 0 < σ ^ 2) x0 c
  rw [Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq l0.le, Real.sqrt_sq σ0.le] at k
  refine k.trans ?_
  rw [div_le_iff₀ σ0]
  linarith

#print axioms kernel_sym
#print axioms pick
#print axioms whole_at
#print axioms whole_sym
#print axioms wide_size
#print axioms cut
#print axioms falls
#print axioms there_is
#print axioms root_near
#print axioms any_strength
end Anystrength
