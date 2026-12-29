import SignalInfo.Extension.RankGap

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

def pathFloor (b : ℝ) : Fin 3 → Fin 3 → ℝ := !![0,b,0; b,0,b; 0,b,0]

theorem pathForced {X : CMat (Fin 3)} (a : X.PosSemidef) (e : ∀ i, X i i = third i)
    (z : X 2 0 = 0) {b : ℝ} (p : 0 < b) (h : b^2 = 1/2)
    (l : b/3 ≤ ‖X 0 1‖) (r : b/3 ≤ ‖X 1 2‖) :
    ‖X 0 1‖ = b/3 ∧ ‖X 1 2‖ = b/3 ∧
    (∀ f : ℝ → ℝ, ∑ i, f (a.isHermitian.eigenvalues i) = f (2/3)+f (1/3)+f 0) ∧
    vNEntropy a.isHermitian = twoEntropy := by
  have k : 0 ≤ (shiftI 0 X).det.re := by
    rw [shiftI,zero_smul,add_zero]
    exact (Complex.le_def.mp a.det_nonneg).1
  have t (s : ℝ) := tripleDet a.isHermitian s
  simp only [e,third,Complex.ofReal_re,triple,z,mul_zero,Complex.zero_re,norm_zero] at t
  rw [t] at k
  have l' := pow_le_pow_left₀ (by positivity : 0 ≤ b/3) l 2
  have r' := pow_le_pow_left₀ (by positivity : 0 ≤ b/3) r 2
  have x : ‖X 0 1‖ = b/3 := by nlinarith
  have y : ‖X 1 2‖ = b/3 := by nlinarith
  simp only [x,y] at t
  exact ⟨x,y,twoSpectrum a (by simp [Matrix.trace,e,← Complex.ofReal_sum,thirds_sum])
    (by rw [t]; nlinarith) (by rw [t]; nlinarith)⟩

/-- Example 1. The free endpoint has strictly more information. -/
theorem pathThree {b : ℝ} (p : 0 < b) (h : b^2 = 1/2) :
    arc b b ∈ Feasible third (pathFloor b) ∧ arc b b 2 0 = 0 ∧
    seriesEntropy (arc b b) = twoEntropy ∧
    ∃ G ∈ Feasible third (pathFloor b), (∀ A ∈ Feasible third (pathFloor b),
      seriesEntropy A ≤ seriesEntropy G) ∧ twoEntropy < seriesEntropy G ∧ 0 < G 2 0 := by
  have w : b^2+b^2=1 := by linarith
  have a : arc b b ∈ Feasible third (pathFloor b) := by
    refine ⟨(arcFactor w).1,arcDiag _ _,?_⟩
    intro i j _
    simp only [third,Real.sqrt_mul_self (by norm_num : (0:ℝ) ≤ 1/3)]
    fin_cases i <;> fin_cases j <;> norm_num [pathFloor,arc]
  have lt : b < 1 := by nlinarith
  have sym : ∀ i j, pathFloor b i j = pathFloor b j i := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have lim : ∀ i j, i ≠ j → pathFloor b i j < 1 := by
    intro i j _; fin_cases i <;> fin_cases j <;> norm_num [pathFloor,lt]
  obtain ⟨G,g,best,nn,_⟩ := strict_bound thirds thirds_sum sym lim
  have pd := g.1.isHermitian.posDef_iff_eigenvalues_pos.mpr
    (maximizer_kkt thirds thirds_sum sym lim g best).1
  have endpos (A : RMat (Fin 3)) (v : A ∈ Feasible third (pathFloor b)) (d : A.PosDef) :
      A 2 0 ≠ 0 := by
    intro z
    have t (i j : Fin 3) (ne : i ≠ j) (l : pathFloor b i j = b) : b/3 ≤ A i j := by
      have m := v.2.2 i j ne
      rw [l,third,third,Real.sqrt_mul_self (by norm_num : (0:ℝ) ≤ 1/3)] at m
      linarith
    have u := d.det_pos
    have s (i j) : A j i = A i j := by simpa using d.isHermitian.apply i j
    rw [det_fin_three,s 0 1,s 1 2,s 2 0,z,v.2.1,v.2.1,v.2.1] at u
    norm_num [third] at u
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ b/3) (t 0 1 (by decide) rfl) 2,
      pow_le_pow_left₀ (by positivity : 0 ≤ b/3) (t 1 2 (by decide) rfl) 2]
  have z : arc b b 2 0 = 0 := show (1:ℝ)/3*0 = 0 from mul_zero _
  refine ⟨a,z,arcValue w,G,g,best,?_,lt_of_le_of_ne (nn _ _) (Ne.symm (endpos _ g pd))⟩
  rw [← arcValue w]
  apply lt_of_le_of_ne (best _ a)
  intro eq
  exact endpos _ a (a.1.isHermitian.posDef_iff_eigenvalues_pos.mpr
    (maximizer_kkt thirds thirds_sum sym lim a (fun A v => (best _ v).trans_eq eq.symm)).1) z

end SignalRead.Extension
