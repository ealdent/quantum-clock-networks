import SliceNoiseExact

/-! # Uniform penalties for an approximate pair of compressed readings -/
noncomputable section
namespace ADM.Slice.Penalty
open Set Filter
open scoped Topology InnerProduct
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1300000

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {T κ M h t : ℝ} {R W : ℝ → Pair.Op E} {Y v : ℝ → Pair.Op F}

/-- Data of one entire segment of a bounded clock, at fixed Planck parameter. -/
structure Floor (T κ M h : ℝ) (R W : ℝ → Pair.Op E) : Prop where
  duration : 0 < T
  margin : 0 < κ
  cap : 0 < M
  planck : 0 < h
  deriv : ∀ t, HasDerivAt R (W t) t
  bounded : ∀ t, |t| ≤ T → ‖R t‖ ≤ 1
  speed : ∀ t, |t| ≤ T → ‖W t‖ ≤ M
  gap : ∀ t, |t| ≤ T → κ * h ≤ ‖R t * W t - W t * R t‖

/-- The coefficient of the approximation penalty is independent of h. -/
def price (κ M : ℝ) : ℝ := κ / (2*M+4)

omit [CompleteSpace E] in
theorem Floor.price_pos (q : Floor T κ M h R W) : 0 < price κ M :=
  div_pos q.margin (by linarith [q.cap])

omit [CompleteSpace E] in
theorem Floor.limit_pos (q : Floor T κ M h R W) : 0 < κ^2*h^2/4 :=
  div_pos (mul_pos (pow_pos q.margin 2) (pow_pos q.planck 2)) (by norm_num)

/-- The total defect counts the product of the two leakage norms and
the two unweighted operator-norm approximation errors. -/
def cost (J : E →ₗᵢ[ℂ] F) (A B : Pair.Op F) (X Z : Pair.Op E) : ℝ :=
  ‖leak J A‖ * ‖leak J B‖ + ‖X - compress J A‖ + ‖Z - compress J B‖

/-- A purely additive version counts the two excess second moments. -/
def additive (J : E →ₗᵢ[ℂ] F) (A B : Pair.Op F) (X Z : Pair.Op E) : ℝ :=
  ‖intrinsic J A‖ + ‖intrinsic J B‖ + ‖X - compress J A‖ + ‖Z - compress J B‖

variable {J : E →ₗᵢ[ℂ] F} {A B : Pair.Op F}

theorem cost_le_additive (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (X Z : Pair.Op E) :
    cost J A B X Z ≤ additive J A B X Z := by
  rw [cost,additive,intrinsic_norm J ha,intrinsic_norm J hb]
  have hm := mul_nonneg (norm_nonneg (leak J A)) (norm_nonneg (leak J B))
  linarith only [sq_nonneg (‖leak J A‖ - ‖leak J B‖),hm]

omit [CompleteSpace E] in
private theorem comm_le (X Z : Pair.Op E) (hx : ‖X‖ ≤ 1) (hz : ‖Z‖ ≤ M) :
    ‖X * Z - Z * X‖ ≤ 2*M := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hz))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hz)))

/-- No bound on the norm of either dilated observable is imposed. For
a reading error greater than one, use the bound on the target itself. -/
theorem Floor.approximate (q : Floor T κ M h R W) (ht : |t| ≤ T)
    (hb : NoiseBounds J A B) :
    price κ M * h ≤ cost J A B (R t) (W t) := by
  have hM := q.cap
  rw [price,div_mul_eq_mul_div,div_le_iff₀' (by positivity),cost]
  apply (q.gap t ht).trans
  have h₁ := mul_nonneg (norm_nonneg (leak J A)) (norm_nonneg (leak J B))
  have h₂ := norm_nonneg (R t - compress J A)
  have h₃ := norm_nonneg (W t - compress J B)
  rcases le_total ‖R t - compress J A‖ 1 with he | he
  · have hX : ‖compress J A‖ ≤ 2 := by
      have hn := norm_le_norm_sub_add (compress J A) (R t)
      rw [norm_sub_rev] at hn
      linarith only [hn,he,q.bounded t ht]
    have hX' := mul_le_mul_of_nonneg_right hX h₃
    have hZ := mul_le_mul_of_nonneg_left (q.speed t ht) h₂
    linarith only [hb.error (R t) (W t),hX',hZ,h₁,h₂,
      mul_nonneg hM.le h₁,mul_nonneg hM.le h₃]
  · apply (comm_le _ _ (q.bounded t ht) (q.speed t ht)).trans
    exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 4)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith only [he,h₁,h₃]))

/-- Exact matching of the reading and rate forces a variance product. -/
theorem Floor.exact (q : Floor T κ M h R W) (ht : |t| ≤ T)
    (hb : NoiseBounds J A B) (hx : compress J A = R t) (hw : compress J B = W t) :
    κ^2*h^2/4 ≤ ‖intrinsic J A‖ * ‖intrinsic J B‖ := by
  have hn := hb.cost hx hw (mul_nonneg q.margin.le q.planck.le) (q.gap t ht)
  rw [mul_pow] at hn
  linarith only [hn]

#print axioms Floor.price_pos
#print axioms cost_le_additive
#print axioms Floor.approximate
#print axioms Floor.exact
end ADM.Slice.Penalty
