import ClockFlow.Overshoot

/-! Reflecting the nested fits at degree 2n gives the finite paired
problem itself. In particular the transient and the detector share
the same finite prediction cost. -/
noncomputable section
namespace ClockFlow.Prediction.Family
open Mirror Module Submodule Filter Topology
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {q : ℝ} (H : Family E ι q)

omit [CompleteSpace E] in
theorem reverse_row (n : ℕ) (i : ι) (j : ℕ) (h : j+2 ≤ 2*n) :
    H.R n (H.row i j) = H.row i (2*n-(j+2)) := by
  rw [row,map_sub,map_smul,map_smul,map_add,H.flip _ _ _ (by omega),H.flip _ _ _ (by omega),
    H.flip _ _ _ (by omega),row,
    show 2*n-(j+2)+1 = 2*n-(j+1) by omega,
    show 2*n-(j+2)+2 = 2*n-j by omega,add_comm (H.v i (2*n-j))]

theorem reverse_fit {m n : ℕ} (d : m+1 = 2*n) (i : ι) :
    H.R n (H.fit m i) ∈ (H.rows m)ᗮ := by
  apply perpendicular
  rintro y z
  have l := ((H.rows m).mem_orthogonal' _).mp (H.fit_mem m i)
  rcases z with ⟨j,k,h,rfl⟩|r
  case inr =>
    exact (H.symmetric n _ y).trans (l _ (subset_span (Or.inr (H.rev m n d y r))))
  have e : inner ℝ (H.R n (H.fit m i)) (H.row j k) =
      inner ℝ (H.fit m i) (H.R n (H.row j k)) := H.symmetric n _ _
  rw [e,H.reverse_row n j k (by omega)]
  exact ((H.rows m).mem_orthogonal' _).mp (H.fit_mem m i) _
    (subset_span (Or.inl ⟨j,2*n-(k+2),by omega,rfl⟩))

theorem eval_again (n : ℕ) (i : ι) (j : ℕ) (h : j ≤ 2*n) :
    H.testMap n (H.v i j) = weight q n j • H.best n i := by
  by_cases a : j ≤ n
  · exact H.eval _ _ _ a
  have g : H.reflect n (H.v i j) = H.reflect n (H.v i (2*n-j)) := by
    rw [reflect_def,reflect_def,← H.flip _ _ _ h,H.twice,add_comm]
  change (H.tests n)ᗮ.starProjection (H.reflect n (H.v i j)) = _
  rw [g]
  change H.testMap n (H.v i (2*n-j)) = _
  rw [H.eval _ _ _ (by omega),weight,weight,Nat.sub_sub_self h,add_comm]

theorem row_eval (n : ℕ) (i : ι) (j : ℕ) (h : j+2 ≤ 2*n) :
    H.testMap n (H.row i j) = 0 := by
  rw [row,map_sub,map_smul,map_smul,map_add,H.eval_again n i _ (by omega),
    H.eval_again n i _ (by omega),H.eval_again n i _ h,smul_smul,← add_smul,smul_smul,
    ← sub_smul,weight,weight,weight]
  have a : (1+q^2)*(q^(j+1)+q^(2*n-(j+1))) -
      q*(q^j+q^(2*n-j)+(q^(j+2)+q^(2*n-(j+2)))) = 0 := by
    rw [show 2*n-j = 2*n-(j+2)+2 by omega,show 2*n-(j+1) = 2*n-(j+2)+1 by omega]
    simp only [pow_succ]
    ring
  rw [a,zero_smul]

theorem joint_fit {m n : ℕ} (d : m+1 = 2*n) (i : ι)
    (z : ∀ x ∈ H.extra m, H.testMap n x = 0) :
    H.testMap n (H.fit m i) = (1+q^(2*n)) • H.best n i := by
  have s : H.v i 0-H.fit m i ∈ (H.rows m).topologicalClosure := by
    rw [← orthogonal_orthogonal_eq_closure]
    exact sub_starProjection_mem_orthogonal _
  have v : H.rows m ≤ LinearMap.ker (H.testMap n) := by
    rw [rows,span_le]
    rintro x (⟨j,k,h,rfl⟩|b)
    · exact H.row_eval n j k (by omega)
    exact z x b
  have c : IsClosed (↑(LinearMap.ker (H.testMap n)) : Set E) :=
    ContinuousLinearMap.isClosed_ker ((H.testMap n).mkContinuous 2 (H.test_bound n))
  have l := topologicalClosure_minimal _ v c s
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero,H.eval _ _ 0 (by omega),weight,pow_zero,
    Nat.sub_zero] at l
  exact l.symm

end ClockFlow.Prediction.Family
