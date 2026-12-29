import SignalInfo.Extension.PrescribedExamples

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

def tableRow (A : RMat (Fin 3)) (r s q : ℝ) :=
  (∀ t : ℝ, A.charpoly.eval t = (t-r)*(t-s)^2) ∧ (A*A).trace = q

theorem uniformRow (b : ℝ) :
    tableRow (equi3 (1/3) b) (1/3+2*b) (1/3-b) (1/3+6*b^2) := by
  constructor
  · intro t
    rw [eval_charpoly,det_fin_three]
    simp [Matrix.scalar,equi3]
    ring
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three,equi3]
  ring

theorem tableSpectra :
    tableRow jozsaD1Gram (1/2) (1/4) (3/8) ∧
    tableRow jozsaD2Gram (1/6) (5/12) (3/8) ∧
    tableRow (equi3 (1/3) (-(1/6))) 0 (1/2) (1/2) ∧
    tableRow (equi3 (1/3) (5/24)) (3/4) (1/8) (19/32) := by
  refine ⟨?_,?_,?_,?_⟩
  · convert uniformRow (1/12) using 1 <;> norm_num [jozsaD1Gram]
  · convert uniformRow (-(1/12)) using 1 <;> norm_num [jozsaD2Gram]
  · convert uniformRow (-(1/6)) using 1 <;> norm_num
  convert uniformRow (5/24) using 1 <;> norm_num

theorem tableEntropy :
    vNEntropy (toComplex_posSemidef jozsaD1Gram_posSemidef).isHermitian = 3/2*Real.log 2 ∧
    vNEntropy (toComplex_posSemidef jozsaD2Gram_posSemidef).isHermitian =
      Real.log 12 - 1/6*Real.log 2 - 5/6*Real.log 5 := by
  refine ⟨jozsaD1Gram_entropy,?_⟩
  have u := vNEntropy_equi3 (a := 1/3) (b := -(1/12)) (by norm_num) (by norm_num)
  refine u.trans ?_
  rw [show (1:ℝ)/3 + 2 * -(1/12) = 2/12 by norm_num,
    show (1:ℝ)/3 - -(1/12) = 5/12 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num)]
  ring

set_option maxHeartbeats 850000 in
theorem cyclePurities (b : ℝ) :
    (fannesH b * fannesH b).trace = 1/4 + b^2/2 ∧
    (fannesAbsH b * fannesAbsH b).trace = 1/4 + b^2/2 ∧
    (fannesGibbs b * fannesGibbs b).trace = 1/4 + b^2/2 + b^4/4 := by
  refine ⟨?_,?_,?_⟩
  · simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_four,fannesH,signedC4]
    ring
  · simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_four,fannesAbsH,unsignedC4]
    ring
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_four,fannesGibbs,unsignedC4,oppC4]
  ring

end SignalRead.Extension
