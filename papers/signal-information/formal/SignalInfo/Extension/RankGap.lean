import SignalInfo.Extension.Arc

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

def unrestricted3 (_ _ : Fin 3) : ℝ := 0

theorem rankTwoBound {A : RMat (Fin 3)} (a : A ∈ Feasible third unrestricted3)
    (l : A.rank ≤ 2) : 5/9 ≤ (A*A).trace ∧ seriesEntropy A ≤ twoEntropy := by
  have z : A.det = 0 := by
    by_contra ne
    have e := rank_of_isUnit A ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ne))
    simp [e] at l
  have nn (i j) (ne : i ≠ j) : 0 ≤ A i j := by simpa [unrestricted3] using a.2.2 i j ne
  have r (i j) : A j i = A i j := by simpa using a.1.isHermitian.apply i j
  have k : (shiftI 0 (toComplex A)).det.re = 0 := by
    rw [shiftI,zero_smul,add_zero,show (toComplex A).det = (A.det : ℂ) from
      (Complex.ofRealHom.map_det A).symm,z,Complex.ofReal_zero,Complex.zero_re]
  have f := k
  rw [realThree a.1 a.2.1] at f
  have b : 1/9 ≤ (A 0 1)^2+(A 1 2)^2+(A 2 0)^2 := by
    linarith only [f,mul_nonneg (mul_nonneg (nn 0 1 (by decide)) (nn 1 2 (by decide)))
      (nn 2 0 (by decide))]
  constructor
  · simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_three,
      a.2.1,third,r 0 1,r 1 2,r 2 0]
    linarith
  have m := realTrace (tr_one thirds_sum a)
  rw [seriesEntropy_eq_vNEntropy a.1 (tr_one thirds_sum a)]
  rcases b.eq_or_lt with j|j
  · exact (twoSpectrum (toComplex_posSemidef a.1) m k
      (by rw [realThree a.1 a.2.1]; linarith)).2.le
  have w : (1:ℝ)^2+0^2 = 1 := by norm_num
  have t : (arc 1 0).trace = 1 := by simp only [Matrix.trace,diag_apply,arcDiag,thirds_sum]
  rw [← arcValue w,seriesEntropy_eq_vNEntropy (arcFactor w).1 t]
  apply le_of_lt
  apply detOrder (toComplex_posSemidef a.1) (toComplex_posSemidef (arcFactor w).1) m (realTrace t)
  intro u hu
  rw [arcDet w,realThree a.1 a.2.1,cubic]
  linarith only [f,mul_lt_mul_of_pos_left j hu]

/-- A cap on the real nonnegative program loses information already in dimension two. -/
theorem rankGap :
    IsGreatest {v | ∃ A ∈ Feasible third unrestricted3, A.rank ≤ 2 ∧ seriesEntropy A = v}
      twoEntropy ∧ twoEntropy < Real.log 2 ∧
    IsGreatest {v | ∃ x : Vectors 3 2, SignalLab.Units x ∧ info thirds x = v} (Real.log 2) := by
  have w : (1:ℝ)^2+0^2 = 1 := by norm_num
  refine ⟨⟨⟨arc 1 0,⟨(arcFactor w).1,arcDiag _ _,?_⟩,(arcFactor w).2,arcValue w⟩,?_⟩,
    twoLess,⟨⟨mbStates,mbStates_unit,mbStates_uniform_entropy⟩,?_⟩⟩
  · intro i j _
    fin_cases i <;> fin_cases j <;> norm_num [unrestricted3,arc]
  · rintro _ ⟨A,a,r,rfl⟩
    exact (rankTwoBound a r).2
  rintro _ ⟨x,u,rfl⟩
  have g := matrix_gibbs_variational (avgState_posSemidef (fun i => (thirds i).le) x)
    (avgState_trace thirds_sum u) (show (0 : CMat (Fin 2)).IsHermitian by simp [IsHermitian])
  simpa [info,Matrix.trace_one] using g

end SignalRead.Extension
