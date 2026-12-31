import SignalInfo.Extension.Complete

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

variable [NeZero n] {b : ℝ}

theorem completeFunctional (l : 0 < b) (u : b < 1) (f : ℝ → ℝ) :
    let a := (1-b)/n
    let h := (completePD (n := n) l u).isHermitian
    let U := h.eigenvectorUnitary.val
    U * diagonal (fun i => f (h.eigenvalues i)) * Uᴴ =
      f a • (1 : RMat (Fin n)) + (f (a+b) - f a) • flatProj n := by
  intro a h U
  let s := (f (a+b)-f a)/b
  have r : U * Uᴴ = 1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff.mp h.eigenvectorUnitary.property
  have w : U * diagonal h.eigenvalues * Uᴴ = completeGram n b := by
    simpa [U,Matrix.star_eq_conjTranspose] using h.spectral_theorem.symm
  have e : diagonal (fun i => f (h.eigenvalues i)) =
      f a • (1 : RMat (Fin n)) + s • (diagonal h.eigenvalues - a • (1 : RMat (Fin n))) := by
    ext i j
    by_cases k : i = j
    · subst j
      have roots : h.eigenvalues i = a ∨ h.eigenvalues i = a+b := completeRoots l u i
      simp only [diagonal_apply_eq,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,
        one_apply_eq,smul_eq_mul,mul_one]
      rcases roots with y|y
      · rw [y,sub_self,mul_zero,add_zero]
      rw [y,add_sub_cancel_left,div_mul_cancel₀ _ l.ne',add_sub_cancel]
    simp [k]
  rw [e,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.sub_mul,Matrix.smul_mul,r,w]
  change _ + s • (a • (1 : RMat (Fin n)) + b • flatProj n - a • 1) = _
  rw [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ l.ne']

/-- The trace against every test function specifies the spectrum with multiplicities. -/
theorem completeSpectrum (l : 0 < b) (u : b < 1) (f : ℝ → ℝ) :
    let a := (1-b)/n
    ∑ i, f ((completePD (n := n) l u).isHermitian.eigenvalues i) =
      f (a+b) + ((n:ℝ)-1)*f a := by
  intro a
  have e := congrArg Matrix.trace (completeFunctional (n := n) l u f)
  have h := (completePD (n := n) l u).isHermitian
  have left : h.eigenvectorUnitary.valᴴ * h.eigenvectorUnitary.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property
  have t : (flatProj n).trace = 1 := uniformSum
  rw [trace_mul_cycle,left,Matrix.one_mul,trace_diagonal,trace_add,trace_smul,trace_smul,
    t,trace_one,Fintype.card_fin,smul_eq_mul,smul_eq_mul] at e
  rw [e]
  unfold a
  ring

theorem completeOptimal (l : 0 < b) (u : b < 1) :
    ∀ A ∈ Feasible (uniform n) (fun _ _ => b), seriesEntropy A ≤ seriesEntropy (completeGram n b) := by
  apply certify uniformPos uniformSum (completeFeasible l u) (completePD l u)
  · intro i j ne
    have e := completeFunctional (n := n) l u Real.log
    change matLog _ = _ at e
    rw [e,Matrix.add_apply,Matrix.smul_apply,one_apply_ne ne,smul_zero,zero_add,
      Matrix.smul_apply,smul_eq_mul,flatProj,of_apply]
    exact mul_nonneg (sub_nonneg.mpr (Real.log_le_log (div_pos (sub_pos.mpr u) cardPos)
      (le_add_of_nonneg_right l.le))) (uniformPos i).le
  intro i j ne
  rw [completeEntries,if_neg ne,uniform,uniform,Real.sqrt_mul_self (by positivity),
    show b/n = 1/(n:ℝ)*b by ring,sub_self,mul_zero]

theorem completeEntropy (l : 0 < b) (u : b < 1) :
    let a := (1-b)/n
    seriesEntropy (completeGram n b) =
      -((a+b)*Real.log (a+b) + ((n:ℝ)-1)*(a*Real.log a)) := by
  intro a
  have g := completeFeasible (n := n) l u
  rw [seriesEntropy_eq_vNEntropy g.1 (tr_one uniformSum g),vNEntropy_toComplex_eq g.1.isHermitian]
  exact congrArg Neg.neg (completeSpectrum l u (fun x => x * Real.log x))

theorem unitEntropyTerm {x : ℝ} (l : 0 < x) (u : x ≤ 1) :
    x*Real.log x ∈ Set.Icc (-1:ℝ) 0 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr l)
  rw [Real.log_inv] at h
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h l.le,mul_inv_cancel₀ l.ne'],
    mul_nonpos_of_nonneg_of_nonpos l.le (Real.log_nonpos l.le u)⟩

/-- A uniform remainder bound for Proposition 2(a). -/
theorem completeGrowth (l : 0 < b) (u : b < 1) :
    |seriesEntropy (completeGram n b) - (1-b)*Real.log n| ≤ 3 := by
  let a := (1-b)/n
  have k : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have y : 0 < 1-b := sub_pos.mpr u
  have r : 0 < a := div_pos y cardPos
  have s : a ≤ 1-b := div_le_self y.le k
  obtain ⟨m,v⟩ := unitEntropyTerm (add_pos r l) (by linarith)
  obtain ⟨j,w⟩ := unitEntropyTerm y (by linarith)
  obtain ⟨f,g⟩ := unitEntropyTerm r (by linarith)
  have t : (n:ℝ)*a = 1-b := mul_div_cancel₀ _ cardPos.ne'
  have h : Real.log a = Real.log (1-b) - Real.log n := Real.log_div y.ne' cardPos.ne'
  rw [completeEntropy l u]
  change |-((a+b)*Real.log (a+b)+((n:ℝ)-1)*(a*Real.log a)) - _| ≤ _
  have eq : ((n:ℝ)-1)*(a*Real.log a) =
      (1-b)*(Real.log (1-b)-Real.log n)-a*Real.log a := by
    rw [← h,sub_mul,one_mul,← mul_assoc,t]
  rw [eq]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end SignalRead.Extension
