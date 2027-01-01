import SignalInfo.GMT.Blocks

/-! A single Hermitian observable tests the sum of the block trace norms.
Each pair has its own polar unitary. The spectral estimate below uses
the eigenvector equation on each fibre, without a graph trace inequality. -/
noncomputable section
namespace SignalRead.Sharp
open SignalRead.GMT SignalInfo Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- A polar unitary on every unordered pair attains both ordered norms.
The identity is optimal on every diagonal block, including the zero block. -/
theorem blockPolar [Nonempty E] {X : CMat (Fin n × E)} (a : X.PosSemidef) :
    ∃ U : Blocks (Fin n) E, Connection U ∧
      ∀ i j, (blk X i j * U j i).trace.re = nuclear (blk X i j) := by
  have polarPair (M : CMat E) : ∃ V : Frame E, (M * V.val).trace.re = nuclear M := by
    obtain ⟨W,w⟩ := unitaryPolar M
    have e : W.valᴴ * M = CFC.sqrt (Mᴴ * M) := by
      calc
        _ = W.valᴴ * (W.val * CFC.sqrt (Mᴴ * M)) := congrArg _ w
        _ = _ := by rw [← Matrix.mul_assoc,left,Matrix.one_mul]
    refine ⟨star W,?_⟩
    change (M * W.valᴴ).trace.re = _
    rw [trace_mul_comm,e,nuclear]
  choose V align using fun i j => polarPair (blk X i j)
  let U : Blocks (Fin n) E :=
    Matrix.of fun i j => if i = j then 1 else if j < i then (V j i).val else (V i j).valᴴ
  have z (i j : Fin n) (l : i < j) :
      U j i = (V i j).val ∧ U i j = (V i j).valᴴ := by
    simp [U,l.ne,l.ne',l,l.not_gt]
  refine ⟨U,⟨by intro i; simp [U],?_,?_⟩,?_⟩
  · intro i j
    rcases lt_trichotomy i j with h | h | h
    · rw [(z i j h).1,(z i j h).2,conjTranspose_conjTranspose]
    · simp [h,U]
    · rw [(z j i h).2,(z j i h).1]
  · intro i j
    rcases lt_trichotomy i j with h | h | h
    · rw [(z i j h).2]
      exact (star (V i j)).property
    · simp [U,h]
    · rw [(z j i h).1]
      exact (V j i).property
  · intro i j
    rcases lt_trichotomy i j with h | h | h
    · rw [(z i j h).1,align]
    · subst j
      have b : (blk X i i).PosSemidef := by
        rw [← compress]
        exact a.conjTranspose_mul_mul_same _
      rw [show U i i = 1 by simp [U],Matrix.mul_one,nuclear,b.isHermitian.eq,
        CFC.sqrt_unique rfl b.nonneg]
    · have e : blk X j i = (blk X i j)ᴴ := by
        ext u w
        exact (a.isHermitian.apply (j,u) (i,w)).symm
      rw [(z j i h).2,reverse_trace a,align,e]
      exact le_antisymm (adjoint_norm _) (by
        simpa only [conjTranspose_conjTranspose] using adjoint_norm (blk X i j)ᴴ)

variable {v : Fin n → ℝ}

/-- If the matrix of block norms is bounded by a rank-one projection,
the absolute value of every eigenvalue is at most one. -/
theorem blockEigenvalue {T : Blocks (Fin n) E} (t : (flat T).IsHermitian)
    (hv : ∀ i, 0 ≤ v i) (sv : ∑ i, v i ^ 2 = 1)
    (dom : ∀ i j, ‖T i j‖ ≤ v i * v j) (z : Fin n × E) :
    |t.eigenvalues z| ≤ 1 := by
  let s := t.eigenvalues z
  let x := (t.eigenvectorBasis z).ofLp
  let y (i : Fin n) (a : E) := x (i,a)
  let F := (EuclideanSpace.equiv E ℂ).symm
  let b (i : Fin n) := ‖F (y i)‖
  let m := ∑ i, v i * b i
  have part (i : Fin n) : ∑ j, T i j *ᵥ y j = s • y i := by
    ext a
    have e : flat T *ᵥ x = s • x := t.mulVec_eigenvectorBasis z
    simpa only [mulVec,dotProduct,Fintype.sum_prod_type,flat,comp_apply,
      Finset.sum_apply,Pi.smul_apply,y] using congrFun e (i,a)
  have rowBound (i : Fin n) : |s| * b i ≤ v i * m := by
    have e : s • F (y i) = ∑ j, F (T i j *ᵥ y j) := by
      rw [← map_sum,part]
      rfl
    calc
      _ = ‖s • F (y i)‖ := by rw [norm_smul,Real.norm_eq_abs]
      _ ≤ ∑ j, ‖F (T i j *ᵥ y j)‖ := by rw [e]; exact norm_sum_le _ _
      _ ≤ v i * m := by
        unfold m
        rw [Finset.mul_sum]
        refine sum_le_sum fun j _ => ?_
        rw [← mul_assoc]
        exact ((T i j).l2_opNorm_mulVec (F (y j))).trans
          (mul_le_mul_of_nonneg_right (dom i j) (norm_nonneg _))
  by_contra! high
  have pos : 0 < m := by
    by_contra! bad
    have vanish (i : Fin n) : b i = 0 := by
      have h := (rowBound i).trans (mul_nonpos_of_nonneg_of_nonpos (hv i) bad)
      exact le_antisymm (nonpos_of_mul_nonpos_right h (zero_lt_one.trans high)) (norm_nonneg _)
    apply t.eigenvectorBasis.orthonormal.ne_zero z
    ext ⟨i,u⟩
    exact congrArg (fun w : EuclideanSpace ℂ E => w u) (norm_eq_zero.mp (vanish i))
  have all : |s| * m ≤ 1 * m := by
    conv_rhs => lhs; rw [← sv]
    rw [Finset.sum_mul]
    conv_lhs => rhs; unfold m
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (rowBound i) (hv i)
  exact high.not_ge (le_of_mul_le_mul_right all pos)

/-- Scale each block unitary by the two endpoint weights. -/
def weightedPolar (v : Fin n → ℝ) (U : Blocks (Fin n) E) : Blocks (Fin n) E :=
  coupled (Matrix.of fun i j => v i * v j) U

theorem polarSquare {U : Blocks (Fin n) E} (u : Connection U) (sv : ∑ i, v i ^ 2 = 1)
    (i : Fin n) : blk (flat (weightedPolar v U) * flat (weightedPolar v U)) i i =
      v i ^ 2 • (1 : CMat E) := by
  let A := weightedPolar v U
  have e : flat A * flat A = flat (A * A) :=
    (map_mul (Matrix.compRingEquiv (Fin n) E ℂ) A A).symm
  rw [e]
  change (A * A) i i = _
  have pair (j : Fin n) : A i j * A j i = (v i ^ 2 * v j ^ 2) • (1 : CMat E) := by
    have unit : U i j * (U i j)ᴴ = 1 := mem_unitaryGroup_iff.mp (u.unit i j)
    simp only [A,weightedPolar,coupled,of_apply,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,u.adj i j,unit]
    congr 1
    ring
  rw [Matrix.mul_apply]
  simp only [pair,← Finset.sum_smul,← Finset.mul_sum,sv,mul_one]

/-- The first and second diagonal blocks match exactly for the same
observable that attains the weighted trace-norm sum. -/
theorem polarObservable [Nonempty E] {X : CMat (Fin n × E)} (a : X.PosSemidef)
    {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (sv : ∑ i, v i ^ 2 = 1) :
    ∃ T : CMat (Fin n × E), ∃ t : T.IsHermitian, (∀ z, t.eigenvalues z ≤ 1) ∧
      (∀ i, blk T i i = v i ^ 2 • (1 : CMat E)) ∧
      (∀ i, blk (T * T) i i = v i ^ 2 • (1 : CMat E)) ∧
      (X * T).trace.re = ∑ i, ∑ j, v i * v j * nuclear (blk X i j) := by
  obtain ⟨U,u,pair⟩ := blockPolar a
  have k : (Matrix.of fun i j => v i * v j).IsHermitian := by
    ext i j
    simp [mul_comm]
  have t : (flat (weightedPolar v U)).IsHermitian := coupled_hermitian k u.adj
  have dom (i j : Fin n) : ‖weightedPolar v U i j‖ ≤ v i * v j := by
    have m : ‖U i j‖ = 1 := frame_norm ⟨_,u.unit i j⟩
    rw [weightedPolar,coupled,of_apply,of_apply,scale,abs_of_nonneg (mul_nonneg (hv i) (hv j)),m,
      mul_one]
  refine ⟨_,t,fun z => (le_abs_self _).trans (blockEigenvalue t hv sv dom z),?_,
    polarSquare u sv,?_⟩
  · intro i
    change weightedPolar v U i i = _
    simp [weightedPolar,coupled,u.one,sq]
  · rw [trace_blocks,Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [weightedPolar,coupled,of_apply,of_apply,Matrix.mul_smul,trace_smul,Complex.smul_re,
      smul_eq_mul,pair,mul_comm (v j)]

end SignalRead.Sharp
