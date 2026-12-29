import SignalInfo.Extension.Prescribed

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

variable [NeZero n] {K : RMat (Fin n)}

omit [NeZero n] in
theorem pairReal (G K : RMat (Fin n)) :
    (toComplex G * toComplex K).trace.re = (G * K).trace := by
  simp [Matrix.trace,Matrix.mul_apply,toComplex,Complex.re_sum]

theorem realVar (a : G.PosSemidef) (tr : G.trace = 1) (k : K.IsHermitian) :
    seriesEntropy G + (G*K).trace ≤ Real.log (exp ℝ K).trace := by
  have h : (toComplex G).trace = 1 := by
    simp [toComplex,Matrix.trace,← Complex.ofReal_sum,show (∑ i, G i i) = 1 from tr]
  have t := upperGibbs (toComplex_posSemidef a) h (toComplex_isHermitian k)
  rwa [realZ,pairReal,← seriesEntropy_eq_vNEntropy a tr] at t

omit [NeZero n] in
theorem realContact (a : G.PosSemidef) (tr : G.trace = 1) (k : K.IsHermitian)
    (m : (exp ℝ K).trace = 1) (t : seriesEntropy G + (G*K).trace = 0) :
    G = exp ℝ K := by
  have h : (toComplex G).trace = 1 := by
    simp [toComplex,Matrix.trace,← Complex.ofReal_sum,show (∑ i, G i i) = 1 from tr]
  have e := gibbsEquality (toComplex_posSemidef a) h (toComplex_isHermitian k)
    (fun _ => 1) (fun _ => zero_le_one) (by simp)
    (by rw [← complexExp]; simpa [toComplex] using
      (show ∑ i, exp ℝ K i i ≤ 1 from m.le))
    (by simpa [pairReal,seriesEntropy_eq_vNEntropy a tr] using t)
  have d : D (fun _ : Fin n => 1) = 1 := by ext i j; simp [D,one_apply]
  rw [d,Matrix.one_mul,← complexExp] at e
  ext i j
  exact Complex.ofReal_inj.mp (congrFun (congrFun e i) j)

omit [NeZero n] in
theorem logPair (a : G.PosSemidef) (tr : G.trace = 1) :
    (G * matLog a.isHermitian).trace = -seriesEntropy G := by
  rw [log_trace,seriesEntropy_eq_vNEntropy a tr]

theorem sparseLogUnique {H : RMat (Fin n)} (g : G.PosDef) (h : H.PosDef)
    (t : G.trace = 1) (s : H.trace = 1)
    (a : ∀ i j, G i j ≠ H i j → matLog g.isHermitian j i = 0)
    (b : ∀ i j, G i j ≠ H i j → matLog h.isHermitian j i = 0) : G = H := by
  have eq (K : RMat (Fin n)) (z : ∀ i j, G i j ≠ H i j → K j i = 0) :
      (G*K).trace = (H*K).trace := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases e : G i j = H i j
    · rw [e]
    rw [z i j e,mul_zero,mul_zero]
  have l := realVar g.posSemidef t (matLog_isHermitian h.isHermitian)
  have r := realVar h.posSemidef s (matLog_isHermitian g.isHermitian)
  rw [eq _ b,exp_matLog _ h.eigenvalues_pos,s,Real.log_one,logPair h.posSemidef s] at l
  rw [← eq _ a,exp_matLog _ g.eigenvalues_pos,t,Real.log_one,logPair g.posSemidef t] at r
  have u := exp_matLog h.isHermitian h.eigenvalues_pos
  refine (realContact g.posSemidef t (matLog_isHermitian h.isHermitian) (by rw [u,s]) ?_).trans u
  rw [eq _ b,logPair h.posSemidef s]
  linarith

end SignalRead.Extension
