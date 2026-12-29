import SignalInfo.GMT.Statements

noncomputable section
namespace SignalRead.GMT
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

theorem expScalar (H : CMat E) : exp ℂ H = exp ℝ H := by
  rw [exp_eq_tsum,exp_eq_tsum]
  exact tsum_congr fun k => by simp [← Complex.coe_smul]

theorem complexExp (K : RMat E) : toComplex (exp ℝ K) = exp ℝ (toComplex K) := by
  let f : RMat E →+* CMat E := Complex.ofRealHom.mapMatrix
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    exact Complex.continuous_ofReal.comp
      ((continuous_apply j).comp (continuous_apply i))
  exact map_exp ℝ f hf K

theorem traceBasis (V : Frame E) (x : E → ℝ) :
    (inBasis V x).trace = ↑(∑ i, x i) := by
  rw [inBasis,trace_mul_cycle,left,Matrix.one_mul,D,trace_diagonal,Complex.ofReal_sum]

theorem definite (V : Frame E) {x : E → ℝ} (h : ∀ i, 0 < x i) :
    (inBasis V x).PosDef := by
  have d : (D x).PosDef := posDef_diagonal_iff.mpr fun i =>
    Complex.pos_iff.mpr ⟨h i,rfl⟩
  apply d.mul_mul_conjTranspose_same
  intro u v eq
  have a := congrArg (fun y => y ᵥ* V.valᴴ) eq
  simpa only [vecMul_vecMul,right,vecMul_one] using a

theorem expDef {H : CMat E} (k : H.IsHermitian) : (exp ℝ H).PosDef := by
  rw [exp_spec k]
  exact definite _ (fun i => Real.exp_pos _)

variable [Nonempty E]

theorem Zpos {H : CMat E} (k : H.IsHermitian) : 0 < Z H :=
  (Complex.pos_iff.mp (expDef k).trace_pos).1

omit [Nonempty E] in
theorem realZ (K : RMat E) : Z (toComplex K) = (exp ℝ K).trace := by
  rw [Z,← complexExp]
  simp [Matrix.trace,toComplex]

theorem upperGibbs {X H : CMat E} (a : X.PosSemidef) (tr : X.trace = 1)
    (k : H.IsHermitian) : vNEntropy a.isHermitian + (X * H).trace.re ≤ Real.log (Z H) := by
  have g := matrix_gibbs_variational a tr k
  rw [expScalar] at g
  exact g

/-- A full-rank witness attaining the variational upper bound. -/
theorem attainGibbs {H : CMat E} (k : H.IsHermitian) :
    ∃ (X : CMat E) (a : X.PosDef), X.trace = 1 ∧
      Real.log (Z H) = vNEntropy a.isHermitian + (X * H).trace.re := by
  let V := k.eigenvectorUnitary
  let r := k.eigenvalues
  let x i := Real.exp (r i) / Z H
  have z := Zpos k
  have t : ∑ i, Real.exp (r i) = Z H := by
    have e : exp ℝ H = inBasis V (fun i => Real.exp (r i)) := exp_spec k
    rw [Z,e,traceBasis,Complex.ofReal_re]
  have s : ∑ i, x i = 1 := by
    unfold x
    rw [← Finset.sum_div,t,div_self z.ne']
  have a := definite V (x := x) (fun i => div_pos (Real.exp_pos _) z)
  refine ⟨_,a,by rw [traceBasis,s,Complex.ofReal_one],?_⟩
  have h : H = inBasis V r := spec k
  have b : (inBasis V x * H).trace.re = ∑ i, x i * r i := by
    rw [h,inBasis_mul,traceBasis,Complex.ofReal_re]
  rw [b,vNEntropy_eq_of_unitary_diag a.isHermitian V.val (left V) (right V) x rfl]
  have logx (i : E) : Real.log (x i) = r i - Real.log (Z H) := by
    unfold x
    rw [Real.log_div (Real.exp_pos _).ne' z.ne',Real.log_exp]
  simp only [logx,mul_sub,sum_sub_distrib,← Finset.sum_mul,s,one_mul]
  ring

end SignalRead.GMT
