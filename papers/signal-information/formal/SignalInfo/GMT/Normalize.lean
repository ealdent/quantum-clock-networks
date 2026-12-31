import SignalInfo.GMT.Gibbs

noncomputable section
namespace SignalRead.GMT
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- Golden--Thompson for a real symmetric matrix and a diagonal matrix.
The weighted Gibbs inequality is applied only on the scalar vertex space. -/
theorem diagonalGT [NeZero n] {K : RMat (Fin n)} (k : K.IsHermitian)
    (z : Fin n → ℝ) (pos : ∀ i, 0 < z i) :
    (exp ℝ (K + Matrix.diagonal (fun i => Real.log (z i)))).trace ≤
      ∑ i, exp ℝ K i i * z i := by
  let r i := Real.log (z i)
  have h := toComplex_isHermitian (k.add (isHermitian_diagonal r))
  have diag (i : Fin n) : 0 < exp ℝ K i i := by
    have ne : (Pi.single i 1 : Fin n → ℂ) ≠ 0 := by simp
    have a := (expDef (toComplex_isHermitian k)).2 _ ne
    rw [← complexExp] at a
    have e : star (Pi.single i 1 : Fin n → ℂ) = Pi.single i 1 := by
      ext j
      simp [Pi.single_apply]
    simpa [toComplex,e] using (Complex.pos_iff.mp a).1
  have p : 0 < ∑ i, exp ℝ K i i * z i :=
    sum_pos (fun i _ => mul_pos (diag i) (pos i)) univ_nonempty
  obtain ⟨X,a,tr,e⟩ := attainGibbs h
  have bound : ∑ i, z i * (exp ℝ (toComplex K) i i).re ≤ ∑ i, exp ℝ K i i * z i := by
    rw [← complexExp]
    exact le_of_eq (sum_congr rfl fun i _ => mul_comm _ _)
  have g := gibbs a.posSemidef tr (toComplex_isHermitian k) z (fun i => (pos i).le)
    (fun i eq => ((pos i).ne' eq).elim) p bound
  have t : (X * toComplex (K + Matrix.diagonal r)).trace.re =
      (X * toComplex K).trace.re + ∑ i, (X i i).re * Real.log (z i) := by
    have d : toComplex (K + Matrix.diagonal r) = toComplex K + D r := by
      ext i j
      by_cases eq : i = j <;> simp [toComplex,D,eq]
    rw [d,Matrix.mul_add,trace_add,Complex.add_re]
    simp [Matrix.trace,D,r]
  rw [← realZ]
  apply (Real.log_le_log_iff (Zpos h) p).mp
  rw [e,t,add_comm (X * toComplex K).trace.re,← add_assoc]
  exact g

/-- Transfer a scalar site shift between the two summands. -/
theorem shiftSite {U : Blocks (Fin n) E} (u : Connection U)
    (K : RMat (Fin n)) (B : Fin n → CMat E) (r : Fin n → ℝ) :
    flat (coupled (K + Matrix.diagonal r) U) + site (fun i => B i + (-r i) • 1) =
      flat (coupled K U) + site B := by
  ext ⟨i,a⟩ ⟨j,c⟩
  by_cases eq : i = j
  · subst j
    simp [flat,coupled,site,comp_apply,u.one,add_smul]
    abel
  · simp [flat,coupled,site,comp_apply,eq]

theorem normalizedToGraph (hyp : Normalized) : GraphBound := by
  intro n _ E _ _ _ K U B k off _ u b
  let z i := Z (B i)
  let r i := Real.log (z i)
  have p i : 0 < z i := Zpos (b i)
  have s : Off (K + Matrix.diagonal r) := by
    intro i j ne
    simpa [ne] using off i j ne
  have h (i : Fin n) : (B i + (-r i) • (1 : CMat E)).IsHermitian :=
    (b i).add (by simp [IsHermitian])
  have a i : Z (B i + (-r i) • 1) = 1 := by
    rw [Z,translated,trace_smul,Complex.smul_re,smul_eq_mul,Real.exp_neg,
      Real.exp_log (p i)]
    exact inv_mul_cancel₀ (p i).ne'
  have t := hyp (k.add (isHermitian_diagonal r)) s u h a
  rw [shiftSite u] at t
  exact t.trans (diagonalGT k z p)

end SignalRead.GMT
