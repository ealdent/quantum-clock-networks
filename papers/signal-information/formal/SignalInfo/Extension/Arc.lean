import SignalInfo.Extension.Triple

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

def arc (x y : ℝ) : RMat (Fin 3) := (1/3 : ℝ) • !![1,x,0; x,1,y; 0,y,1]

theorem arcFactor {x y : ℝ} (h : x^2+y^2 = 1) :
    (arc x y).PosSemidef ∧ (arc x y).rank ≤ 2 := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := !![1,x,0; 0,y,1]
  have e : arc x y = (1/3 : ℝ) • (Aᴴ*A) := by
    unfold arc
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,Matrix.mul_apply,Fin.sum_univ_two]
    nlinarith
  rw [e]
  refine ⟨(posSemidef_conjTranspose_mul_self A).smul (by norm_num),?_⟩
  rw [← Matrix.smul_mul]
  exact (rank_mul_le_right _ _).trans (by simpa using rank_le_card_height A)

theorem arcDiag (x y : ℝ) (i : Fin 3) : arc x y i i = third i := by
  fin_cases i <;> norm_num [arc,third]

theorem realTrace {A : RMat (Fin n)} (t : A.trace = 1) :
    (toComplex A).trace = 1 := by
  simp [toComplex,Matrix.trace,← Complex.ofReal_sum,show ∑ i, A i i = 1 from t]

theorem realThree {A : RMat (Fin 3)} (a : A.PosSemidef) (e : ∀ i, A i i = third i)
    (t : ℝ) : (shiftI t (toComplex A)).det.re =
      (1/3+t)^3 - (1/3+t)*((A 0 1)^2+(A 1 2)^2+(A 2 0)^2) + 2*(A 0 1*A 1 2*A 2 0) := by
  rw [tripleDet (toComplex_posSemidef a).isHermitian]
  simp only [triple,toComplex,Matrix.map_apply,e,third,Complex.ofReal_re,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,← Complex.ofReal_mul]
  ring

def cubic (t : ℝ) := (1/3+t)^3 - (1/3+t)*(1/9)

theorem arcDet {x y : ℝ} (h : x^2+y^2 = 1) (t : ℝ) :
    (shiftI t (toComplex (arc x y))).det.re = cubic t := by
  rw [realThree (arcFactor h).1 (arcDiag _ _)]
  change (1/3+t)^3 - (1/3+t)*((1/3*x)^2+(1/3*y)^2+(1/3*0)^2) +
    2*(1/3*x*(1/3*y)*(1/3*0)) = _
  unfold cubic
  linear_combination -(1/3+t)/9*h

theorem arcValue {x y : ℝ} (h : x^2+y^2 = 1) :
    seriesEntropy (arc x y) = twoEntropy := by
  have m : (arc x y).trace = 1 := by simp only [Matrix.trace,diag_apply,arcDiag,thirds_sum]
  rw [seriesEntropy_eq_vNEntropy (arcFactor h).1 m]
  exact (twoSpectrum (toComplex_posSemidef (arcFactor h).1) (realTrace m) (by rw [arcDet h]; norm_num [cubic])
    (by rw [arcDet h]; norm_num [cubic])).2

theorem twoLess : twoEntropy < Real.log 2 := by
  have l := Real.log_lt_log (by norm_num : (0:ℝ) < 3^3) (by norm_num : (3:ℝ)^3 < 2^5)
  rw [Real.log_pow,Real.log_pow] at l
  norm_num at l
  unfold twoEntropy
  linarith

end SignalRead.Extension
