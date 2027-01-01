import Goodwave
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

/- **Slopes of every order in many variables.**

**What is proved.** On a bounded set a smooth function of many variables is given by its slopes up to any order, and what is left is at most a number times the next power of the distance (`orders_near`). A slope of the order `j` is a sum over products of `j` distances (`words`). So what it adds to an answer of the state is at most its size times the sums of the state against the wave and `j` distances (`one_order`). This is Taylor's formula, in the form needed in `Everyhistory`. -/
namespace Manyorders
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave

/-- **Any order along a line.** If the last slope changes by at most `L`, a function is given by its slopes at the start up to `L`. -/
theorem orders {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {L : ℝ} : ∀ (m : ℕ) {g : ℕ → ℝ → F}, (∀ j < m, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (g j) (g (j + 1) t) t) → (∀ t ∈ Icc (0 : ℝ) 1, ‖g m t - g m 0‖ ≤ L) →
    ∀ t ∈ Icc (0 : ℝ) 1, ‖g 0 t - ∑ j ∈ Finset.range (m + 1), (t ^ j / j.factorial) • g j 0‖ ≤ L := by
  intro m
  induction m with
  | zero => intro g _ small t ht; simpa using small t ht
  | succ m ih =>
    intro g d small t ht
    have L0 : 0 ≤ L := (norm_nonneg _).trans (small 0 ⟨le_rfl, zero_le_one⟩)
    have next := ih (g := fun j => g (j + 1)) (fun j hj => d (j + 1) (by omega)) small
    have power : ∀ (j : ℕ) (t : ℝ), HasDerivAt (fun t : ℝ => t ^ (j + 1) / (j + 1).factorial) (t ^ j / j.factorial) t := fun j t => by
      refine ((hasDerivAt_pow (j + 1) t).div_const _).congr_deriv ?_
      have : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    have slope : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => g 0 t - ∑ j ∈ Finset.range (m + 1 + 1), (t ^ j / j.factorial) • g j 0) (g 1 t - ∑ j ∈ Finset.range (m + 1), (t ^ j / j.factorial) • g (j + 1) 0) t := fun t ht => by
      have sum : HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range (m + 1 + 1), (t ^ j / j.factorial) • g j 0) (∑ j ∈ Finset.range (m + 1), (t ^ j / j.factorial) • g (j + 1) 0) t := by
        have e : (fun t : ℝ => ∑ j ∈ Finset.range (m + 1 + 1), (t ^ j / j.factorial) • g j 0) = fun t : ℝ => ∑ j ∈ Finset.range (m + 1), (t ^ (j + 1) / (j + 1).factorial) • g (j + 1) 0 + g 0 0 := by
          funext t
          rw [Finset.sum_range_succ']
          simp
        rw [e]
        exact (HasDerivAt.fun_sum fun j _ => (power j t).smul_const (g (j + 1) 0)).add_const _
      exact (d 0 (by omega) t ht).sub sum
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := L) (fun t ht => (slope t ht).hasDerivWithinAt) next ⟨le_rfl, zero_le_one⟩ ht
    have start : g 0 0 - ∑ j ∈ Finset.range (m + 1 + 1), ((0 : ℝ) ^ j / j.factorial) • g j 0 = 0 := by
      rw [Finset.sum_range_succ']
      simp
    beta_reduce at this
    rw [start, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at this
    exact this.trans (mul_le_of_le_one_right L0 ht.2)

/-- **What is smooth changes at most in proportion to the distance**, on a bounded set. -/
theorem steady_near {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} (smooth : ContDiff ℝ 1 G) {k : Set E} (kc : IsCompact k) :
    ∃ L, 0 ≤ L ∧ ∀ q x : E, (∀ t ∈ Icc (0 : ℝ) 1, q + t • x ∈ k) → ∀ t ∈ Icc (0 : ℝ) 1, ‖G (q + t • x) - G q‖ ≤ L * ‖x‖ := by
  obtain ⟨L, hL⟩ := kc.exists_bound_of_continuousOn (smooth.continuous_fderiv le_rfl).continuousOn
  refine ⟨|L|, abs_nonneg _, fun q x hx t ht => ?_⟩
  have path : ∀ t : ℝ, HasDerivAt (fun t : ℝ => q + t • x) x t := fun t => (((hasDerivAt_id t).smul_const x).const_add q).congr_deriv (one_smul ℝ x)
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => G (q + t • x)) (fderiv ℝ G (q + t • x) x) t := fun t => ((smooth.differentiable le_rfl) _).hasFDerivAt.comp_hasDerivAt t (path t)
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := |L| * ‖x‖) (fun u _ => (d u).hasDerivWithinAt)
    (fun u hu => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((hL _ (hx u hu)).trans (le_abs_self L)) (norm_nonneg x))) ⟨le_rfl, zero_le_one⟩ ht
  rw [zero_smul, add_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at this
  exact this.trans (mul_le_of_le_one_right (by positivity) ht.2)

/-- The part of a function that its slopes at `q` up to the order `m` give at the distance `x`. -/
noncomputable def given {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → F) (q : E) (m : ℕ) (x : E) : F := ∑ j ∈ Finset.range m, (1 / (j.factorial : ℝ)) • iteratedFDeriv ℝ j G q fun _ => x

/-- **Any order in many variables**: on a bounded set a smooth function is given by its slopes up to the order `m`, and what is left is at most a number times the power `m + 1` of the distance. -/
theorem orders_near {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {m : ℕ} (smooth : ContDiff ℝ (m + 1 : ℕ) G) {k : Set E} (kc : IsCompact k) :
    ∃ L, 0 ≤ L ∧ ∀ q x : E, (∀ t ∈ Icc (0 : ℝ) 1, q + t • x ∈ k) → ‖G (q + x) - given G q (m + 1) x‖ ≤ L * ‖x‖ ^ (m + 1) := by
  have last : ContDiff ℝ 1 (iteratedFDeriv ℝ m G) := smooth.iteratedFDeriv_right (by push_cast; rw [add_comm])
  obtain ⟨L, L0, hL⟩ := steady_near last kc
  refine ⟨L, L0, fun q x hx => ?_⟩
  have path : ∀ t : ℝ, HasDerivAt (fun t : ℝ => q + t • x) x t := fun t => (((hasDerivAt_id t).smul_const x).const_add q).congr_deriv (one_smul ℝ x)
  have d : ∀ j < m, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ j G (q + t • x) fun _ => x) (iteratedFDeriv ℝ (j + 1) G (q + t • x) fun _ => x) t := fun j hj t _ => by
    have a : Differentiable ℝ (iteratedFDeriv ℝ j G) := smooth.differentiable_iteratedFDeriv (by exact_mod_cast (by omega : j < m + 1))
    have b := (a (q + t • x)).hasFDerivAt.comp_hasDerivAt t (path t)
    have c := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) F fun _ => x).hasFDerivAt.comp_hasDerivAt t b
    refine c.congr_deriv ?_
    rw [iteratedFDeriv_succ_apply_left]
    rfl
  have key := orders (L := L * ‖x‖ ^ (m + 1)) m (g := fun j t => iteratedFDeriv ℝ j G (q + t • x) fun _ => x) d (fun t ht => by
    beta_reduce
    rw [zero_smul, add_zero, ← ContinuousMultilinearMap.sub_apply]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc _ ≤ L * ‖x‖ * ‖x‖ ^ m := mul_le_mul_of_nonneg_right (hL q x hx t ht) (by positivity)
      _ = _ := by ring) 1 ⟨zero_le_one, le_rfl⟩
  simpa only [one_smul, zero_smul, add_zero, iteratedFDeriv_zero_apply, one_pow, given] using key

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A step is the sum of steps in all directions. -/
theorem steps (x : ι → ℝ) : x = ∑ i, x i • along i := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hi => by rw [Pi.smul_apply, along_other hi.symm, smul_zero]) fun h => absurd (Finset.mem_univ j) h, Pi.smul_apply, along_self, smul_eq_mul, mul_one]

theorem along_norm (i : ι) : ‖along i‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by
  rcases eq_or_ne j i with h | h
  · rw [h, along_self, norm_one]
  · rw [along_other h, norm_zero]; exact zero_le_one

/-- A slope of the order `j` as a sum over all products of `j` distances. -/
theorem words {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ} (D : ContinuousMultilinearMap ℝ (fun _ : Fin j => ι → ℝ) F) (x : ι → ℝ) : (D fun _ => x) = ∑ r : Fin j → ι, (∏ k, x (r k)) • D fun k => along (r k) := by
  conv_lhs => rw [show (fun _ : Fin j => x) = fun _ : Fin j => ∑ i, x i • along i from funext fun _ => steps x]
  rw [ContinuousMultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun r _ => ContinuousMultilinearMap.map_smul_univ _ _ _

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **One order.** What a slope of the order `j` adds to what one sees is at most its size times the sums of the state against the wave and `j` distances. -/
theorem one_order [CompleteSpace W] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : Set (ι → ℝ)} (kc : IsCompact k) {f : (ι → ℝ) → ℂ} (cf : Continuous f) (zf : ∀ q ∉ k, f q = 0) {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) (z : ι → ℝ) {j : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin j => ι → ℝ) F) (Λ : F →L[ℝ] W →L[ℂ] W) {B : ℝ} (hB : ∀ r : Fin j → ι, ‖∫ q, (((∏ k, (q - z) (r k) : ℝ) : ℂ) * f q) • Ψ q‖ ≤ B) :
    ‖∫ q, f q • Λ (D fun _ => q - z) (Ψ q)‖ ≤ Fintype.card ι ^ j * (‖Λ‖ * ‖D‖) * B := by
  have e : ∀ q, f q • Λ (D fun _ => q - z) (Ψ q) = ∑ r : Fin j → ι, Λ (D fun k => along (r k)) ((((∏ k, (q - z) (r k) : ℝ) : ℂ) * f q) • Ψ q) := fun q => by
    rw [words D, map_sum, ContinuousLinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, ← Complex.coe_smul, smul_smul, mul_comm]
  have i : ∀ r : Fin j → ι, Integrable fun q => (((∏ k, (q - z) (r k) : ℝ) : ℂ) * f q) • Ψ q := fun r => by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro kc fun q hq => by simp [zf q hq])
    have : Continuous fun q : ι → ℝ => ∏ k, (q - z) (r k) := continuous_finset_prod _ fun k _ => by fun_prop
    fun_prop
  simp only [e]
  rw [integral_finset_sum _ fun r _ => (Λ (D fun k => along (r k))).integrable_comp (i r)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖Λ‖ * ‖D‖ * B) fun r _ => ?_).trans_eq ?_)
  · rw [ContinuousLinearMap.integral_comp_comm _ (i r)]
    have s : ‖Λ (D fun k => along (r k))‖ ≤ ‖Λ‖ * ‖D‖ := by
      refine (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((D.le_opNorm _).trans ?_) (norm_nonneg _))
      exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun k _ => along_norm _)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul s (hB r) (norm_nonneg _) (by positivity))
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
end

#print axioms orders
#print axioms steady_near
#print axioms orders_near
#print axioms steps
#print axioms along_norm
#print axioms words
#print axioms one_order
end Manyorders
