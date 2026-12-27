import Frontiers.signal_information.extensions.Quadratic

/-! The finite-dimensional relative entropy inequality for a basis
measurement. U changes from the first eigenbasis to the second. V
changes from the measurement basis to the second eigenbasis. The
second operator need only be positive, with the stated support. -/
namespace SignalRead
open SignalInfo Matrix Finset
noncomputable section

variable {N : Type*} [Fintype N]

theorem row_zero {A : CMat N} {x : N → ℝ} (hx : ∀ i, 0 ≤ x i) {j : N}
    (h : row A x j = 0) {i : N} (p : x i ≠ 0) : A j i = 0 := by
  have e : ‖A j i‖^2 * x i = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (sq_nonneg ‖A j k‖) (hx k))).mp h i
      (mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_right p))

variable [DecidableEq N]

theorem support {x y : N → ℝ} (U V : Frame N)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (s : ∀ j, y j = 0 → row U.val x j = 0)
    (k : N) (b : row V.valᴴ y k = 0) : row (V.valᴴ * U.val) x k = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases z : x i = 0
  · rw [z,mul_zero]
  have e : (V.valᴴ * U.val) k i = 0 := by
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro j _
    by_cases q : y j = 0
    · rw [row_zero hx (s j q) z,mul_zero]
    · rw [row_zero hy b q,zero_mul]
  simp [e]

theorem columns (U : Frame N) (x : N → ℝ) :
    (∑ i, ∑ j, ‖U.val j i‖^2 * x i) = ∑ i, x i := by
  rw [sum_comm]
  exact row_total U x

theorem rows (U : Frame N) (y : N → ℝ) :
    (∑ i, ∑ j, ‖U.val j i‖^2 * y j) = ∑ j, y j := by
  have a := row_total (star U) y
  change (∑ i, ∑ j, ‖U.valᴴ i j‖^2 * y j) = ∑ j, y j at a
  simpa only [adj_sq] using a

theorem measured (U V : Frame N) {x y : N → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (s : ∀ j, y j = 0 → row U.val x j = 0) :
    (∑ k, rel (row (V.valᴴ * U.val) x k) (row V.valᴴ y k)) ≤
      (∑ i, x i * Real.log (x i)) - ∑ j, row U.val x j * Real.log (y j) := by
  let W : Frame N := star V * U
  have e : V.val * W.val = U.val := by
    change V.val * (V.valᴴ * U.val) = U.val
    rw [← Matrix.mul_assoc,right,Matrix.one_mul]
  have h := compare (fun r : N × N => x r.1) (fun r => y r.2)
    (fun r => ‖U.val r.2 r.1‖^2) (row W.val x) (row V.valᴴ y)
    (fun r => hx r.1) (fun r => hy r.2) (by
      rintro ⟨i,j⟩ hj
      by_cases a : x i = 0
      · simp [a]
      · simp [row_zero hx (s j hj) a])
    (row_ge _ hx) (row_ge _ hy) (support U V hx hy s)
    (by rw [Fintype.sum_prod_type,columns,row_total])
    (by rw [Fintype.sum_prod_type,rows];exact (row_total (star V) _).symm)
    (by
      intro t ht
      rw [Fintype.sum_prod_type,← e]
      exact quadratic V W hx hy t ht)
  refine h.trans_eq ?_
  rw [Fintype.sum_prod_type]
  have a (i j : N) : ‖U.val j i‖^2 * rel (x i) (y j) =
      ‖U.val j i‖^2 * (x i * Real.log (x i)) -
      (‖U.val j i‖^2 * x i) * Real.log (y j) := by unfold rel; ring
  simp only [a,sum_sub_distrib,columns U (fun i => x i * Real.log (x i))]
  congr 1
  rw [sum_comm]
  simp only [row,Finset.sum_mul]

/- The scalar Gibbs step for a non-normalized reference.
Terms with zero output weight vanish without invoking log zero. -/
omit [DecidableEq N] in
theorem variational {a b : N → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (sa : ∑ i, a i = 1) (hs : ∀ i, b i = 0 → a i = 0)
    (k : N → ℝ) {L : ℝ} (pos : 0 < L) (bound : ∑ i, b i * Real.exp (k i) ≤ L) :
    (∑ i, a i*k i) - (∑ i, rel (a i) (b i)) ≤ Real.log L := by
  have h (i : N) :
      a i * k i - rel (a i) (b i) - a i * Real.log L ≤ b i * Real.exp (k i) / L - a i := by
    rcases (hb i).eq_or_lt with z|u
    · simp [rel,hs i z.symm,← z]
    have w := SignalInfo.scalar_tangent (a i) (Real.log (b i)+k i-Real.log L) (ha i)
    rw [Real.exp_sub,Real.exp_add,Real.exp_log u,Real.exp_log pos] at w
    unfold rel
    linarith
  have e := sum_le_sum (s := univ) (fun i _ => h i)
  simp only [sum_sub_distrib,← Finset.sum_mul,sa,one_mul,← Finset.sum_div] at e
  linarith [(div_le_one pos).mpr bound]

end
end SignalRead
