import ModularTime.AreaFluctuation

/-! Weighted number cutoff for the excited-to-excited part of the
dilation generator. Only the columns below the cutoff are needed. The
row and column types may differ and each entry may act on spectators. -/
noncomputable section
namespace ModularTime.Gowdy.Meter
open Finset Real
set_option maxHeartbeats 800000

variable {I L H : Type*} [Fintype I] [Fintype L] [NormedAddCommGroup H]

theorem ladder_band {k a n d : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a)
    (hn : 1 ≤ n) (hd : d ≤ n+2) :
    k + a*d ≤ 3*(k+a*n) := by
  linarith only [hk,mul_le_mul_of_nonneg_left hn ha,mul_le_mul_of_nonneg_left hd ha]

/-- The number of quanta in a circular doublet is x+y. After the
reference vacuum expectation is subtracted, only the diagonal and
one simultaneous raising/lowering pair remain. -/
theorem ladder_row {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 1 ≤ x+y) (χ : ℝ) :
    |χ| * (x+y) + √(1+χ^2)*(√(x*y)+√((x+1)*(y+1))) ≤
      (|χ|+2*√(1+χ^2)) * (x+y) := by
  have am (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a*b) ≤ (a+b)/2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [sq_nonneg (a-b)]⟩
  have h : √(x*y)+√((x+1)*(y+1)) ≤ 2*(x+y) := by
    linarith only [hn,am x y hx hy,am (x+1) (y+1) (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (1+χ^2))]

theorem row_bound (a v : L → ℝ) (ha : ∀ l, 0 ≤ a l) :
    (∑ l, a l*v l)^2 ≤ (∑ l, a l)*(∑ l, a l*(v l)^2) := by
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun l => √(a l)) (fun l => √(a l)*v l)
  simpa only [← mul_assoc,← sq,mul_pow,Real.sq_sqrt (ha _)] using hh

/-- Apply a rectangular matrix to a vector on the retained columns.
The transition bound costs at most a factor of three because a
doublet already containing one quantum can gain at most two more. -/
theorem occupation {C J : ℝ} (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (a : I → L → ℝ) (T : I → L → H) (v k : L → ℝ) (r : I → ℝ)
    (hk : ∀ l, k l ∈ Set.Icc 0 J) (ha : ∀ i l, 0 ≤ a i l)
    (hT : ∀ i l, ‖T i l‖ ≤ a i l * v l)
    (hr : ∀ i, ∑ l, a i l ≤ C*r i)
    (hc : ∀ l, ∑ i, a i l ≤ C*k l)
    (hs : ∀ i l, a i l ≠ 0 → r i ≤ 3*k l) :
    (∑ i, ‖∑ l, T i l‖^2) ≤ 3*C^2*J*∑ l, k l*(v l)^2 := by
  have step (i : I) : ‖∑ l, T i l‖^2 ≤
      ∑ l, 3*C*J*(a i l*(v l)^2) := by
    have h := (norm_sum_le univ (T i)).trans (sum_le_sum (fun l _ => hT i l))
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ((row_bound (a i) v (ha i)).trans ?_)
    rw [mul_sum]
    apply sum_le_sum
    intro l _
    by_cases hz : a i l = 0
    · simp [hz]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (ha i l) (sq_nonneg _))
    linarith only [hr i,mul_le_mul_of_nonneg_left (hs i l hz) hC,
      mul_le_mul_of_nonneg_left (hk l).2 hC]
  apply le_trans (sum_le_sum (fun i _ => step i))
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro l _
  rw [← mul_sum,← sum_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc l) (sq_nonneg _))
    (by positivity : 0 ≤ 3*C*J)).trans_eq (by ring)

theorem tail {Ω : Type*} (s : Finset Ω) (w k : Ω → ℝ) {J : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hk : ∀ i ∈ s, J ≤ k i) :
    J * ∑ i ∈ s, w i ≤ ∑ i ∈ s, k i*w i := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hk i hi) (hw i hi)

end ModularTime.Gowdy.Meter
