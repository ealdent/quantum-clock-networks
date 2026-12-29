import SignalInfo.Extension.GoldenOptimal

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {E : Type} [Fintype E] [DecidableEq E]

open SignalInfo.BlockDomination SignalLab
variable {n : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {K G : RMat (Fin n)} {R : Ensemble n E} {U : Blocks (Fin n) E}
  {q : Fin n → E → ℝ}

/-- On each active edge, commutation intertwines the two local densities. -/
theorem goldenEdges (h : Commute (flat (coupled K U)) (D (fibreWeight q)))
    (i j : Fin n) (nz : K i j ≠ 0) : U i j * D (q j) = D (q i) * U i j := by
  apply smul_right_injective (CMat E) nz
  dsimp only
  rw [← Matrix.smul_mul,← Matrix.mul_smul]
  ext a b
  have e := congrArg (fun A => A (i,a) (j,b)) h.eq
  simpa only [D,mul_diagonal,diagonal_mul,fibreWeight,flat,comp_apply,coupled,of_apply] using e

/-- Entries between unequal log weights vanish on the actual supports. -/
theorem goldenLogEdges (h : Commute (restrictQ (fibreWeight q) (flat (coupled K U)))
    (supportLog (fibreWeight q))) (i j : Fin n) (nz : K i j ≠ 0) (a b : E)
    (ai : q i a ≠ 0) (bj : q j b ≠ 0) (e : U i j a b ≠ 0) :
    Real.log (q i a) = Real.log (q j b) := by
  let x : Live (fibreWeight q) := ⟨(i,a),ai⟩
  let y : Live (fibreWeight q) := ⟨(j,b),bj⟩
  have d := congrArg (fun A => A x y) h.eq
  simp only [supportLog,D,mul_diagonal,diagonal_mul,restrictEntry,flat,comp_apply,
    coupled,of_apply,Matrix.smul_apply,Complex.real_smul,fibreWeight,x,y] at d
  rw [mul_comm _ (↑(Real.log (q j b)) : ℂ)] at d
  exact Complex.ofReal_injective
    (mul_right_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr nz) e) d.symm)

theorem goldenBlocks (e : R.density p = exp ℝ (flat (coupled K U)) * D (fibreWeight R.weights))
    (i j : Fin n) :
    blk (R.density p) i j = exp ℝ (coupled K U) i j * D (R.weights j) := by
  rw [flat_exp] at e
  rw [e]
  ext v w
  simp [D,blk,flat,comp_apply,mul_diagonal,fibreWeight]

end SignalRead.Extension
