import Twofold

/- **The determinant with two blocks, for every number of rows and in the limit.** The first file on this subject, `Twofold`, has the functions with the poles. Here the determinant is written down exactly, with a determinant that has two rows, and its limit is found. -/
namespace Bothways
open MeasureTheory Filter Topology Least Minors Pointed Szego Rising Leftover Twofold
open Matrix (fromBlocks)
open scoped ComplexConjugate Real InnerProductSpace

/-- The factor with two poles, by which the blocks differ. -/
noncomputable def pole (d b z : ℂ) : ℂ := d * z * ((1 - b * z) * (z - b))⁻¹

/-- The coefficients of the polynomial that splits off. -/
noncomputable def rest' (b : ℂ) (k j : ℕ) : ℂ := (1 - b ^ 2)⁻¹ * if j ≤ k then b ^ (k - j) else b ^ (j - k)

/-- **Partial fractions**, for powers below the number of rows. -/
theorem fractions {b z : ℂ} (n1 : 1 - b ^ 2 ≠ 0) (n2 : 1 - b * z ≠ 0) (n3 : z - b ≠ 0) (k m : ℕ) : z ^ k * (z * ((1 - b * z) * (z - b))⁻¹) = b / (1 - b ^ 2) * b ^ k * (z - b)⁻¹ + b / (1 - b ^ 2) * b ^ m * (z ^ (k + m + 1) * (1 - b * z)⁻¹) + ∑ j ∈ Finset.range (k + m + 1), rest' b k j * z ^ j := by
  induction m with
  | zero =>
    have g := geom_sum₂_mul z b (k + 1)
    have e : ∑ j ∈ Finset.range (k + 0 + 1), rest' b k j * z ^ j = (1 - b ^ 2)⁻¹ * ∑ j ∈ Finset.range (k + 1), z ^ j * b ^ (k + 1 - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [rest', if_pos (by have := Finset.mem_range.mp hj; omega), Nat.add_sub_cancel]
      ring
    have g' : ∑ j ∈ Finset.range (k + 1), z ^ j * b ^ (k + 1 - 1 - j) = (z ^ (k + 1) - b ^ (k + 1)) / (z - b) := by rw [eq_div_iff n3, g]
    have n4 : (1 - b * z) * (z - b) ≠ 0 := mul_ne_zero n2 n3
    have p1 : z ^ k * (z * ((1 - b * z) * (z - b))⁻¹) = z ^ (k + 1) * (1 - b ^ 2) / ((1 - b ^ 2) * ((1 - b * z) * (z - b))) := by
      field_simp
      ring
    have p2 : b / (1 - b ^ 2) * b ^ k * (z - b)⁻¹ + b / (1 - b ^ 2) * 1 * (z ^ (k + 1) * (1 - b * z)⁻¹) + (1 - b ^ 2)⁻¹ * ((z ^ (k + 1) - b ^ (k + 1)) / (z - b)) = (b ^ (k + 1) * (1 - b * z) + b * z ^ (k + 1) * (z - b) + (z ^ (k + 1) - b ^ (k + 1)) * (1 - b * z)) / ((1 - b ^ 2) * ((1 - b * z) * (z - b))) := by
      field_simp
      ring
    rw [e, g', add_zero, pow_zero, p1, p2]
    congr 1
    ring
  | succ m ih =>
    rw [ih, show k + (m + 1) + 1 = (k + m + 1) + 1 by ring, Finset.sum_range_succ _ (k + m + 1), rest', if_neg (by omega), show k + m + 1 - k = m + 1 by omega]
    field_simp
    ring

section pair
variable {β : ℕ → ℂ} (fβ : Fast β) (real : ∀ k, conj (β k) = β k) {b : ℂ} (hb : ‖b‖ < 1)

include hb in
theorem square_apart : 1 - b ^ 2 ≠ 0 := fun h => by
  have := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one, norm_pow] at this
  exact absurd this.symm (pow_lt_one₀ (norm_nonneg _) hb two_ne_zero).ne

include hb in
theorem pole_mild' (d : ℂ) : Mild (pole d b) := by
  refine (continuous_const.mul rim_continuous).mul (Continuous.inv₀ ?_ fun θ => mul_ne_zero ?_ (rim_apart hb θ))
  · exact (continuous_const.sub (continuous_const.mul rim_continuous)).mul (rim_continuous.sub continuous_const)
  · simpa using probe_rim (b := conj b) (by rwa [RCLike.norm_conj]) θ

/-- The functions in the second block. -/
noncomputable def others (d : ℂ) (n : ℕ) (k : Fin (n + 1)) : Circle := on (fun z => z ^ (k : ℕ) * pole d b z * lift β z) (((Mild.pow _).mul (pole_mild' hb d)).mul (lift_mild fβ))

/-- The two functions with a pole, and the two functionals. -/
noncomputable def few (n : ℕ) : Fin 2 → Circle := ![first fβ hb, second fβ hb n]
noncomputable def duals (n : ℕ) : Fin 2 → Circle := ![third (β := β) hb, fourth fβ hb n]

noncomputable def leftover (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := gram (fun i => rest (rows fβ n) (few fβ hb n i)) fun i => rest (rows fβ n) (few fβ hb n i)
noncomputable def reached (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := gram (duals fβ hb n) (duals fβ hb n) - gram (fun i => rest (rows fβ.neg n) (duals fβ hb n i)) fun i => rest (rows fβ.neg n) (duals fβ hb n i)

include real in
/-- **All functions of the second block come from the two**, up to polynomials. -/
theorem others_rest (d : ℂ) (n : ℕ) (k : Fin (n + 1)) : rest (rows fβ n) (others fβ hb d n k) = ∑ i, (d • gram (duals fβ hb n) (rows fβ.neg n)) i k • rest (rows fβ n) (few fβ hb n i) := by
  have hk : (k : ℕ) + (n - k) = n := by have := k.2; omega
  have mp : Mild fun z => d * poly (fun j : Fin (n + 1) => rest' b k j) z * lift β z := ((Mild.const d).mul (poly_mild _)).mul (lift_mild fβ)
  have e : others fβ hb d n k = ((d * (b / (1 - b ^ 2) * b ^ (k : ℕ))) • first fβ hb + (d * (b / (1 - b ^ 2) * b ^ (n - k))) • second fβ hb n) + d • ∑ j : Fin (n + 1), rest' b k j • rows fβ n j := by
    rw [rows_poly fβ fun j : Fin (n + 1) => rest' b k j, others, first, second, on_smul, on_smul, on_smul, on_add, on_add]
    refine on_same _ _ fun θ => ?_
    have n1 := square_apart hb
    have n2 : 1 - b * rim θ ≠ 0 := by simpa using probe_rim (b := conj b) (by rwa [RCLike.norm_conj]) θ
    have f := fractions n1 n2 (rim_apart hb θ) k (n - k)
    rw [hk, Finset.sum_range] at f
    rw [pole, probe, Complex.conj_conj, poly]
    linear_combination (d * lift β (rim θ)) * f
  rw [e, rest_add, rest_smul, rest_none (rows_unit fβ n) fun j : Fin (n + 1) => rest' b k j, smul_zero, add_zero, rest_add, rest_smul, rest_smul, Fin.sum_univ_two]
  congr 2
  · show _ = d * ⟪third (β := β) hb, rows fβ.neg n k⟫_ℂ
    rw [third_rows fβ]
  · show _ = d * ⟪fourth fβ hb n, rows fβ.neg n k⟫_ℂ
    rw [fourth_rows fβ real]

theorem reached_eq (n : ℕ) : gram (duals fβ hb n) (rows fβ.neg n) * (gram (rows fβ.neg n) (rows fβ.neg n))⁻¹ * (gram (duals fβ hb n) (rows fβ.neg n)).conjTranspose = reached fβ hb n := by
  rw [reached, ← gram_rest (rows_unit fβ.neg n), sub_sub_cancel, gram_adjoint]

include real in
/-- **The determinant with two blocks**, for every number of rows. -/
theorem pair_det {q : ℝ} (q0 : 0 < q) {d : ℂ} (hu : ∀ θ, ‖lift β (rim θ)‖ ^ 4 * (1 - ‖pole d b (rim θ)‖ ^ 2) = q) (n : ℕ) :
    (fromBlocks (gram (rows fβ n) (rows fβ n)) (gram (rows fβ n) (others fβ hb d n)) (gram (others fβ hb d n) (rows fβ n)) (gram (rows fβ n) (rows fβ n))).det
      = ((size β (n + 1) * (q ^ (n + 1) * size (-β) (n + 1)) : ℝ) : ℂ) * (1 + ((‖d‖ ^ 2 / q : ℝ) : ℂ) • (leftover fβ hb n * reached fβ hb n)).det := by
  have qc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q0.ne'
  have under : gram (rows fβ n) (rows fβ n) - gram (others fβ hb d n) (others fβ hb d n) = (q : ℂ) • gram (rows fβ.neg n) (rows fβ.neg n) := by
    ext j k
    show ⟪rows fβ n j, rows fβ n k⟫_ℂ - ⟪others fβ hb d n j, others fβ hb d n k⟫_ℂ = q * ⟪rows fβ.neg n j, rows fβ.neg n k⟫_ℂ
    simp only [rows, others, on_inner]
    rw [← integral_const_mul, ← integral_sub]
    · refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      beta_reduce
      have h0 := lift_ne β (rim θ)
      have h1 := (map_ne_zero (starRingEnd ℂ)).mpr h0
      have u : ((‖lift β (rim θ)‖ ^ 4 * (1 - ‖pole d b (rim θ)‖ ^ 2) : ℝ) : ℂ) = (q : ℂ) := by rw [hu θ]
      have sq : ∀ x : ℂ, ((‖x‖ : ℝ) : ℂ) ^ 2 = x * conj x := fun x => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have u' : (lift β (rim θ) * conj (lift β (rim θ))) ^ 2 * (1 - pole d b (rim θ) * conj (pole d b (rim θ))) = q := by
        rw [← sq, ← sq, ← u]
        push_cast
        ring
      rw [lift_neg, ← u']
      simp only [map_mul, map_pow, map_inv₀]
      field_simp
    · exact averaged ((Complex.continuous_conj.comp ((Mild.pow _).mul (lift_mild fβ))).mul ((Mild.pow _).mul (lift_mild fβ)))
    · exact averaged ((Complex.continuous_conj.comp (((Mild.pow _).mul (pole_mild' hb d)).mul (lift_mild fβ))).mul (((Mild.pow _).mul (pole_mild' hb d)).mul (lift_mild fβ)))
  have R := rows_unit fβ.neg n
  have R' : IsUnit ((q : ℂ) • gram (rows fβ.neg n) (rows fβ.neg n)).det := by
    rw [Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ qc)).mul R
  rw [blocks (rows_unit fβ n), under, gram_few (others_rest fβ real hb d n), low_rank R']
  have inv : ((q : ℂ) • gram (rows fβ.neg n) (rows fβ.neg n))⁻¹ = (q : ℂ)⁻¹ • (gram (rows fβ.neg n) (rows fβ.neg n))⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ qc, one_smul, Matrix.mul_nonsing_inv _ R]
  have m : (d • gram (duals fβ hb n) (rows fβ.neg n)) * ((q : ℂ) • gram (rows fβ.neg n) (rows fβ.neg n))⁻¹ * (d • gram (duals fβ hb n) (rows fβ.neg n)).conjTranspose = ((‖d‖ ^ 2 / q : ℝ) : ℂ) • reached fβ hb n := by
    rw [inv, ← reached_eq, Matrix.conjTranspose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    have : d * star d = ((‖d‖ ^ 2 : ℝ) : ℂ) := by rw [← Complex.normSq_eq_norm_sq]; exact Complex.mul_conj d
    push_cast at this ⊢
    rw [← this]
    ring
  rw [m, Matrix.mul_smul, Matrix.det_smul, rows_table, rows_table, (climb fβ _).2, (climb fβ.neg _).2, Fintype.card_fin]
  rw [leftover]
  push_cast
  ring

/-! ### The limit -/

theorem self_inner (x : Circle) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

/-- If a vector gets near to vectors of a fixed length, its length has this limit. -/
theorem length_near {x y : ℕ → Circle} {l : ℝ} (h : Tendsto (fun n => x n - y n) atTop (𝓝 0)) (hy : ∀ n, ‖y n‖ ^ 2 = l) : Tendsto (fun n => ⟪x n, x n⟫_ℂ) atTop (𝓝 l) := by
  have l0 : 0 ≤ l := (hy 0) ▸ sq_nonneg _
  have e : ∀ n, ‖y n‖ = √l := fun n => by rw [← hy n, Real.sqrt_sq (norm_nonneg _)]
  have t : Tendsto (fun n => ‖x n‖) atTop (𝓝 √l) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp h)
    rw [← e n]
    exact abs_norm_sub_norm_le _ _
  have t2 := (Complex.continuous_ofReal.tendsto _).comp (t.pow 2)
  rw [Real.sq_sqrt l0] at t2
  exact t2.congr fun n => (self_inner _).symm

include real in
theorem leftover_limit : Tendsto (leftover fβ hb) atTop (𝓝 !![(left β b : ℂ), 0; 0, (left β b : ℂ)]) := by
  have a : Tendsto (fun n => rest (rows fβ n) (first fβ hb) - first' (β := β) hb) atTop (𝓝 0) := by
    simpa using (first_limit fβ hb).sub_const (first' (β := β) hb)
  have off : Tendsto (fun n => ⟪rest (rows fβ n) (first fβ hb), rest (rows fβ n) (second fβ hb n)⟫_ℂ) atTop (𝓝 0) := by
    obtain ⟨B, hB⟩ := second_bound fβ hb
    have t := (tendsto_zero_iff_norm_tendsto_zero.mp a).mul_const B
    rw [zero_mul] at t
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) t)
    have e : ⟪rest (rows fβ n) (first fβ hb), rest (rows fβ n) (second fβ hb n)⟫_ℂ = ⟪rest (rows fβ n) (first fβ hb) - first' (β := β) hb, second fβ hb n⟫_ℂ := by
      rw [inner_sub_left, cross_none fβ hb n, sub_zero, ← inner_conj_symm, rest_inner (rows_unit fβ n), inner_conj_symm]
    rw [e]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _))
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact length_near a fun _ => first_norm hb
  · exact off
  · have := (Complex.continuous_conj.tendsto _).comp off
    rw [map_zero] at this
    exact this.congr fun n => inner_conj_symm _ _
  · exact length_near (second_limit fβ real hb) (second_norm fβ hb)

include real in
theorem reached_limit : Tendsto (reached fβ hb) atTop (𝓝 !![(right β b : ℂ), 0; 0, (right β b : ℂ)]) := by
  have t3 := third_limit fβ hb
  have t4 := fourth_limit fβ hb
  have o := third_fourth fβ real hb
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · have := (t3.inner (𝕜 := ℂ) t3).const_sub (right β b : ℂ)
    rw [inner_zero_left, sub_zero] at this
    refine this.congr fun n => ?_
    show _ = ⟪third (β := β) hb, third (β := β) hb⟫_ℂ - _
    rw [self_inner (third (β := β) hb), third_norm]
    rfl
  · have := o.sub (t3.inner (𝕜 := ℂ) t4)
    rw [inner_zero_left, sub_zero] at this
    exact this
  · have := ((Complex.continuous_conj.tendsto _).comp o).sub (t4.inner (𝕜 := ℂ) t3)
    rw [inner_zero_left, map_zero, sub_zero] at this
    refine this.congr fun n => ?_
    show conj ⟪third (β := β) hb, fourth fβ hb n⟫_ℂ - _ = _
    rw [inner_conj_symm]
    rfl
  · have := (t4.inner (𝕜 := ℂ) t4).const_sub (right β b : ℂ)
    rw [inner_zero_left, sub_zero] at this
    refine this.congr fun n => ?_
    show _ = ⟪fourth fβ hb n, fourth fβ hb n⟫_ℂ - _
    rw [self_inner (fourth fβ hb n), fourth_norm fβ real]
    rfl

include real in
/-- **The limit of the small determinant.** -/
theorem small_limit (s : ℂ) : Tendsto (fun n => (1 + s • (leftover fβ hb n * reached fβ hb n)).det) atTop (𝓝 ((1 + s * (left β b * right β b)) ^ 2)) := by
  have c : Continuous fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ => (1 + s • (p.1 * p.2)).det := (continuous_const.add ((continuous_fst.matrix_mul continuous_snd).const_smul s)).matrix_det
  have t := (c.tendsto _).comp ((leftover_limit fβ real hb).prodMk_nhds (reached_limit fβ real hb))
  have e : (1 + s • ((!![(left β b : ℂ), 0; 0, (left β b : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) * !![(right β b : ℂ), 0; 0, (right β b : ℂ)])).det = (1 + s * (left β b * right β b)) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp
    ring
  rw [← e]
  exact t
end pair

#print axioms fractions
#print axioms square_apart
#print axioms pole_mild'
#print axioms others_rest
#print axioms reached_eq
#print axioms pair_det
#print axioms self_inner
#print axioms length_near
#print axioms leftover_limit
#print axioms reached_limit
#print axioms small_limit
end Bothways
