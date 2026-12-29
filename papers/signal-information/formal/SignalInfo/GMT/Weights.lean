import SignalInfo.GMT.Statements

noncomputable section
namespace SignalRead.GMT
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- In orthonormal coordinates, the off-diagonal denominator is
√m_i √m_j. The diagonal is minus time times the weighted degree. -/
def generator (t : ℝ) (m : Fin n → ℝ) (b : RMat (Fin n)) : RMat (Fin n) :=
  Matrix.of fun i j => if i = j then -t * (∑ l, b i l) / m i
    else t * b i j / (Real.sqrt (m i) * Real.sqrt (m j))

def FiniteGMT : Prop :=
  ∀ {n : ℕ} [NeZero n] {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (t : ℝ) (m : Fin n → ℝ) (b : RMat (Fin n)) (U : Blocks (Fin n) E)
    (V : Fin n → CMat E), 0 < t → (∀ i, 0 < m i) → b.IsHermitian →
    (∀ i j, 0 ≤ b i j) → (∀ i, b i i = 0) → Connection U →
    (∀ i, (V i).IsHermitian) →
    Z (flat (coupled (generator t m b) U) + site (fun i => (-t) • V i)) ≤
      ∑ i, exp ℝ (generator t m b) i i * Z ((-t) • V i)

theorem fromWeights (hyp : GraphBound) : FiniteGMT := by
  intro n _ E _ _ _ t m b U V ht hm sym pos zero u v
  have p i := Real.sqrt_pos.mpr (hm i)
  apply hyp _ _ _ u
  · intro i
    rw [IsHermitian,conjTranspose_smul,star_trivial,(v i).eq]
  · ext i j
    by_cases ij : i = j
    · subst j; simp
    have e : b j i = b i j := by simpa using sym.apply i j
    simp [generator,ij,Ne.symm ij,e,mul_comm (Real.sqrt (m i))]
  · intro i j ne
    rw [generator,of_apply,if_neg ne]
    exact div_nonneg (mul_nonneg ht.le (pos i j)) (mul_pos (p i) (p j)).le
  · refine ⟨_,p,?_⟩
    ext i
    have e (j : Fin n) :
        generator t m b i j * Real.sqrt (m j) =
          t / Real.sqrt (m i) * b i j -
          (if i = j then t / Real.sqrt (m i) * ∑ l, b i l else 0) := by
      by_cases ij : i = j
      · subst j
        rw [generator,of_apply,if_pos rfl,zero,mul_zero,if_pos rfl,zero_sub]
        field_simp [(p i).ne',(hm i).ne']
        ring_nf
        simp [Real.sq_sqrt (hm i).le]
      rw [generator,of_apply,if_neg ij,if_neg ij,sub_zero]
      field_simp [(p i).ne',(p j).ne']
    simp [mulVec,dotProduct,e,sum_sub_distrib,← Finset.mul_sum]

theorem toWeights (hyp : FiniteGMT) : GraphBound := by
  intro n _ E _ _ _ K U B k off ker u hB
  obtain ⟨x,h,e⟩ := ker
  let b : RMat (Fin n) := Matrix.of fun i j => if i = j then 0 else x i * x j * K i j
  have sym : b.IsHermitian := by
    ext i j
    have a : K j i = K i j := by simpa using k.apply i j
    by_cases ij : i = j
    · subst j; simp
    simp [b,ij,Ne.symm ij,a,mul_comm (x j)]
  have pos (i j : Fin n) : 0 ≤ b i j := by
    by_cases ij : i = j
    · simp [b,ij]
    rw [show b i j = x i * x j * K i j from if_neg ij]
    exact mul_nonneg (mul_pos (h i) (h j)).le (off i j ij)
  have degree (i : Fin n) : (∑ j, b i j) = -(x i ^ 2 * K i i) := by
    have g (j : Fin n) : b i j = x i * (K i j * x j) -
        (if i = j then x i ^ 2 * K i i else 0) := by
      by_cases ij : i = j
      · subst j; simp [b]; ring
      simp [b,ij]; ring
    have r : ∑ j, K i j * x j = 0 := congrFun e i
    simp_rw [g]
    rw [sum_sub_distrib,← Finset.mul_sum,r]
    simp
  have a : generator 1 (fun i => x i ^ 2) b = K := by
    ext i j
    by_cases ij : i = j
    · subst j
      rw [generator,of_apply,if_pos rfl,degree]
      field_simp [(h i).ne']

    rw [generator,of_apply,if_neg ij,Real.sqrt_sq (h i).le,Real.sqrt_sq (h j).le,
      show b i j = _ from if_neg ij,one_mul,mul_div_cancel_left₀ _ (mul_pos (h i) (h j)).ne']
  have q := hyp 1 (fun i => x i ^ 2) b U (fun i => -B i) zero_lt_one
    (fun i => pow_pos (h i) _) sym pos (fun i => by simp [b]) u (fun i => (hB i).neg)
  simpa [a] using q

end SignalRead.GMT
