import Slit
import Mathlib.Algebra.Polynomial.Roots

/- **From a ladder of points to all weights.** A recipe averages over one, two, three or more instants, each time with a weight. Suppose its value does not change if one looks at it from one more point, for all points far to the right. Points in a row, each one step from the next, together give a factor with a whole number in it. The value is a polynomial in this number, so one can put any other number in its place. -/
namespace Rungs
open MeasureTheory Filter Topology Set Slit

/-- A recipe: a weight for each number of instants, up to some largest number. No instant lies in the stretch from `p` to `q`. The measures are arbitrary, so sharp instants are allowed. -/
structure Recipe (p q : ℝ) where
  size : ℕ
  μ : ∀ n, Measure (Fin n → ℝ)
  G : ∀ n, (Fin n → ℝ) → ℂ
  int : ∀ n, Integrable (G n) (μ n)
  gap : ∀ n t, (∃ j, t j ∈ Ioo p q) → G n t = 0

variable {p q : ℝ} (A : Recipe p q)

/-- The average of a product over the instants. -/
noncomputable def value (u : ℝ → ℂ) : ℂ := ∑ n ∈ Finset.range A.size, ∫ t, A.G n t * ∏ j, u (t j) ∂A.μ n

theorem product_small {n : ℕ} {u : ℝ → ℂ} {K : ℝ} (t : Fin n → ℝ) (h : ∀ j, ‖u (t j)‖ ≤ K) : ‖∏ j, u (t j)‖ ≤ K ^ n := by
  rw [norm_prod]
  calc _ ≤ ∏ _j : Fin n, K := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => h j
    _ = K ^ n := by simp

theorem product_measurable {n : ℕ} {u : ℝ → ℂ} (hu : Measurable u) : Measurable fun t : Fin n → ℝ => ∏ j, u (t j) :=
  Finset.measurable_prod _ fun j _ => hu.comp (measurable_pi_apply j)

theorem term_integrable (n : ℕ) {f : (Fin n → ℝ) → ℂ} (hf : Measurable f) {K : ℝ} (h : ∀ t, ‖f t‖ ≤ K) : Integrable (fun t => A.G n t * f t) (A.μ n) := by
  refine ((A.int n).norm.mul_const K).mono' ((A.int n).aestronglyMeasurable.mul hf.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h t) (norm_nonneg _)

theorem value_small {u : ℝ → ℂ} {K : ℝ} (h : ∀ t, ‖u t‖ ≤ K) : ‖value A u‖ ≤ ∑ n ∈ Finset.range A.size, (∫ t, ‖A.G n t‖ ∂A.μ n) * K ^ n := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((A.int n).norm.mul_const _) (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (product_small t fun j => h _) (norm_nonneg _)

variable {v : ℝ → ℂ}

/-- The value seen from one more point is smooth in this point, off the line and in the gap. -/
theorem value_smooth (hv : Measurable v) {K : ℝ} (hK : ∀ t, ‖v t‖ ≤ K) {y : ℂ} (hy : y ∈ open_ p q) : DifferentiableAt ℂ (fun y => value A fun t => (1 + kern y t) * v t) y := by
  obtain ⟨r, r0, hr⟩ := room hy
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  unfold value
  refine DifferentiableAt.fun_sum fun n _ => ?_
  refine Ends.holo (F := fun y t => A.G n t * ∏ j, (1 + kern y (t j)) * v (t j)) (bound := fun t => ‖A.G n t‖ * ((1 + r⁻¹) * K) ^ n) r0 ((A.int n).norm.mul_const _) (fun w _ => ?_) (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t w hw => ?_)
  · exact (A.int n).aestronglyMeasurable.mul (product_measurable (((kern_measurable w).const_add 1).mul hv)).aestronglyMeasurable
  · by_cases g : ∃ j, t j ∈ Ioo p q
    · simp only [A.gap n t g, zero_mul]
      exact differentiableOn_const _
    · push_neg at g
      refine DifferentiableOn.const_mul (DifferentiableOn.fun_finset_prod fun j _ => DifferentiableOn.mul_const (DifferentiableOn.const_add _ fun w hw => ?_) _) _
      have ne : w - 1 + t j * Complex.I ≠ 0 := norm_pos_iff.mp (r0.trans_le (hr w hw (t j) (g j)))
      exact (((differentiableAt_id.sub_const _).add_const _).inv ne).differentiableWithinAt
  · by_cases g : ∃ j, t j ∈ Ioo p q
    · simp [A.gap n t g]
    · push_neg at g
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left (product_small (u := fun s => (1 + kern w s) * v s) t fun j => ?_) (norm_nonneg _)
      rw [norm_mul]
      refine mul_le_mul ((norm_add_le _ _).trans ?_) (hK _) (norm_nonneg _) (by positivity)
      rw [norm_one, kern, norm_inv]
      linarith [inv_anti₀ r0 (hr w hw (t j) (g j))]

/-- Seen from far away nothing is added. -/
theorem value_far (hv : Measurable v) {K : ℝ} (hK : ∀ t, ‖v t‖ ≤ K) : Tendsto (fun r : ℝ => value A fun t => (1 + kern r t) * v t) atTop (𝓝 (value A v)) := by
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have small : ∀ r : ℝ, 2 ≤ r → ∀ t, ‖kern r t‖ ≤ (r - 1)⁻¹ := fun r hr t => kern_small (by linarith) (by rw [Complex.ofReal_re]; exact le_abs_self _) t
  have near : ∀ t, Tendsto (fun r : ℝ => (1 + kern r t) * v t) atTop (𝓝 (v t)) := fun t => by
    have k : Tendsto (fun r : ℝ => kern r t) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ((eventually_ge_atTop 2).mono fun r hr => small r hr t) ?_
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    simpa using (k.const_add 1).mul_const (v t)
  refine tendsto_finset_sum _ fun n _ => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖A.G n t‖ * (2 * K) ^ n) (Eventually.of_forall fun r => ?_) ?_ ((A.int n).norm.mul_const _) (Eventually.of_forall fun t => ?_)
  · exact (A.int n).aestronglyMeasurable.mul (product_measurable (((kern_measurable r).const_add 1).mul hv)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 2] with r hr
    refine Eventually.of_forall fun t => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left (product_small (u := fun s => (1 + kern r s) * v s) t fun j => ?_) (norm_nonneg _)
    rw [norm_mul]
    refine mul_le_mul ((norm_add_le _ _).trans ?_) (hK _) (norm_nonneg _) (by positivity)
    have one : (r - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [norm_one]
    linarith [small r hr (t j)]
  · exact (tendsto_finset_prod _ fun j _ => near (t j)).const_mul _

/-- **One more point adds nothing**, if what is seen from it can be continued across the line. -/
theorem value_same (pq : p < q) (hv : Measurable v) {K : ℝ} (hK : ∀ t, ‖v t‖ ≤ K) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F Blur.far) {C L : ℝ} (bF : ∀ y : ℂ, 3 / 4 ≤ y.re → ‖F y‖ ≤ C)
    (e : ∀ y : ℂ, L < y.re → F y = value A fun t => (1 + kern y t) * v t) {y : ℂ} (hy : L < y.re) : value A (fun t => (1 + kern y t) * v t) = value A v := by
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  let D := ∑ n ∈ Finset.range A.size, (∫ t, ‖A.G n t‖ ∂A.μ n) * (5 * K) ^ n
  refine around (P := fun y => value A fun t => (1 + kern y t) * v t) (C := max C D) pq (fun y hy => value_smooth A hv hK hy) (fun y hy => ?_) hF (fun y hy => (bF y hy).trans (le_max_left _ _)) e (value_far A hv hK) hy
  refine (value_small A (K := 5 * K) fun t => ?_).trans (le_max_right _ _)
  rw [norm_mul]
  refine mul_le_mul ((norm_add_le _ _).trans ?_) (hK _) (norm_nonneg _) (by norm_num)
  have := kern_small (by norm_num) hy t
  rw [norm_one]
  norm_num at this
  linarith

/-- The factors that belong to a list of numbers and points. -/
noncomputable def factor (l : List (ℂ × ℂ)) (t : ℝ) : ℂ := (l.map fun p => 1 + p.1 * kern p.2 t).prod

theorem factor_cons (c y : ℂ) (l : List (ℂ × ℂ)) (t : ℝ) : factor ((c, y) :: l) t = (1 + c * kern y t) * factor l t := by simp [factor]

theorem factor_append (l m : List (ℂ × ℂ)) (t : ℝ) : factor (l ++ m) t = factor l t * factor m t := by simp [factor]

theorem factor_measurable (l : List (ℂ × ℂ)) : Measurable (factor l) := by
  induction l with
  | nil => exact measurable_const
  | cons p l ih =>
    have : factor (p :: l) = fun t => (1 + p.1 * kern p.2 t) * factor l t := funext fun t => factor_cons p.1 p.2 l t
    rw [this]
    exact (((kern_measurable _).const_mul _).const_add _).mul ih

theorem factor_small (l : List (ℂ × ℂ)) (h : ∀ p ∈ l, 1 < p.2.re) : ∃ K, ∀ t, ‖factor l t‖ ≤ K := by
  induction l with
  | nil => exact ⟨1, fun t => by simp [factor]⟩
  | cons p l ih =>
    obtain ⟨K, hK⟩ := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    have p1 := h p List.mem_cons_self
    refine ⟨(1 + ‖p.1‖ * (p.2.re - 1)⁻¹) * K, fun t => ?_⟩
    rw [factor_cons, norm_mul]
    have pos : 0 < (p.2.re - 1)⁻¹ := inv_pos.mpr (by linarith)
    refine mul_le_mul ((norm_add_le _ _).trans ?_) (hK t) (norm_nonneg _) (by positivity)
    rw [norm_one, norm_mul]
    have := mul_le_mul_of_nonneg_left (kern_small (by linarith) (le_abs_self (p.2.re - 1)) t) (norm_nonneg p.1)
    linarith

/-- **Points in a row.** Points one step apart give a factor with a whole number. -/
theorem row {y : ℂ} (hy : 1 < y.re) (m : ℕ) (t : ℝ) : factor ((List.range m).map fun i : ℕ => ((1 : ℂ), y + i)) t = 1 + m * kern y t := by
  have ne : ∀ i : ℕ, y + i - 1 + t * Complex.I ≠ 0 := fun i e => by
    have := congrArg Complex.re e
    simp at this
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  induction m with
  | zero => simp [factor]
  | succ m ih =>
    rw [List.range_succ, List.map_append, factor_append, ih]
    have n0 := ne 0
    have nm := ne m
    simp only [List.map_cons, List.map_nil, factor, List.prod_cons, List.prod_nil, kern, Nat.cast_zero, add_zero, Nat.cast_succ] at *
    field_simp
    ring

/-- The value as a polynomial in one of the numbers. -/
noncomputable def poly (y : ℂ) (v : ℝ → ℂ) : Polynomial ℂ := ∑ n ∈ Finset.range A.size, ∑ s : Finset (Fin n), Polynomial.C (∫ t, A.G n t * ((∏ j ∈ s, kern y (t j)) * ∏ j, v (t j)) ∂A.μ n) * Polynomial.X ^ s.card

theorem poly_eval (hv : Measurable v) {K : ℝ} (hK : ∀ t, ‖v t‖ ≤ K) {y : ℂ} (hy : 1 < y.re) (c : ℂ) : (poly A y v).eval c = value A fun t => (1 + c * kern y t) * v t := by
  rw [poly, value, Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.eval_finset_sum]
  have pos : 0 < (y.re - 1)⁻¹ := inv_pos.mpr (by linarith)
  have i : ∀ s : Finset (Fin n), Integrable (fun t => A.G n t * ((∏ j ∈ s, kern y (t j)) * ∏ j, v (t j))) (A.μ n) := fun s => by
    refine term_integrable A n (K := ((y.re - 1)⁻¹) ^ s.card * K ^ n) ((Finset.measurable_prod _ fun j _ => (kern_measurable y).comp (measurable_pi_apply j)).mul (product_measurable hv)) fun t => ?_
    rw [norm_mul]
    refine mul_le_mul ?_ (product_small t fun j => hK _) (norm_nonneg _) (by positivity)
    rw [norm_prod]
    calc _ ≤ ∏ _j ∈ s, (y.re - 1)⁻¹ := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => kern_small (by linarith) (le_abs_self (y.re - 1)) _
      _ = _ := by simp
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  simp only [← integral_mul_const]
  rw [← integral_finset_sum _ fun s _ => (i s).mul_const _]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show ∑ s : Finset (Fin n), A.G n t * ((∏ j ∈ s, kern y (t j)) * ∏ j, v (t j)) * c ^ s.card = A.G n t * ∏ j, (1 + c * kern y (t j)) * v (t j)
  rw [Finset.prod_mul_distrib, Finset.prod_one_add, Finset.powerset_univ, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  ring

/-- **All numbers.** Suppose the value is the same for all lists of points far to the right. Then it is the same for all lists of points there with any numbers in front. -/
theorem all_numbers {L : ℝ} (L1 : 1 ≤ L) {c : ℂ} (h : ∀ ys : List ℂ, (∀ y ∈ ys, L < y.re) → value A (factor (ys.map fun y => (1, y))) = c) (l : List (ℂ × ℂ)) (hl : ∀ p ∈ l, L < p.2.re) : value A (factor l) = c := by
  suffices key : ∀ (l : List (ℂ × ℂ)) (ys : List ℂ), (∀ p ∈ l, L < p.2.re) → (∀ y ∈ ys, L < y.re) → value A (factor (l ++ ys.map fun y => (1, y))) = c by
    have := key l [] hl (by simp)
    simpa using this
  intro l
  induction l with
  | nil => intro ys _ hys; exact h ys hys
  | cons p l ih =>
    intro ys hl hys
    obtain ⟨m, y⟩ := p
    have y1 : L < y.re := hl (m, y) List.mem_cons_self
    have rest : ∀ p ∈ l, L < p.2.re := fun p hp => hl p (List.mem_cons_of_mem _ hp)
    let v := factor (l ++ ys.map fun y => (1, y))
    obtain ⟨K, hK⟩ := factor_small (l ++ ys.map fun y => ((1 : ℂ), y)) fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · linarith [rest p hp]
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
        linarith [hys y hy]
    have ev := poly_eval A (factor_measurable (l ++ ys.map fun y => ((1 : ℂ), y))) hK (y := y) (by linarith)
    have whole : ∀ k : ℕ, (poly A y v).eval (k : ℂ) = c := fun k => by
      rw [ev]
      have := ih (((List.range k).map fun i : ℕ => y + i) ++ ys) rest fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
          rw [Complex.add_re, Complex.natCast_re]
          linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
        · exact hys z hz
      rw [← this]
      congr 1
      funext t
      have r := row (y := y) (by linarith) k t
      rw [List.map_append, factor_append, factor_append, factor_append, ← r, List.map_map]
      simp only [Function.comp_def]
      ring
    have const : poly A y v = Polynomial.C c := by
      refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k : ℂ)) Nat.cast_injective fun k => ?_)
      show (poly A y v).eval (k : ℂ) = (Polynomial.C c).eval (k : ℂ)
      rw [whole, Polynomial.eval_C]
    have := ev m
    rw [show poly A y (factor (l ++ ys.map fun y => (1, y))) = Polynomial.C c from const, Polynomial.eval_C] at this
    rw [this]
    congr 1

#print axioms product_small
#print axioms product_measurable
#print axioms term_integrable
#print axioms value_small
#print axioms value_smooth
#print axioms value_far
#print axioms value_same
#print axioms factor_cons
#print axioms factor_append
#print axioms factor_measurable
#print axioms factor_small
#print axioms row
#print axioms poly_eval
#print axioms all_numbers
end Rungs
