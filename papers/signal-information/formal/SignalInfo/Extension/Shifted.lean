import SignalInfo.Extension.ErrorLimit

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {r : ℝ} {X Y : CMat E}

def shiftI (r : ℝ) (X : CMat E) := X + r • (1 : CMat E)

theorem shiftPositive (x : X.PosSemidef) (h : 0 < r) : (shiftI r X).PosDef := by
  rw [shiftI,add_comm]
  exact (Matrix.PosDef.one.smul h).add_posSemidef x

theorem shiftSpec (x : X.PosSemidef) (r : ℝ) :
    shiftI r X = inBasis x.isHermitian.eigenvectorUnitary
      (fun i => x.isHermitian.eigenvalues i + r) := by
  let U := x.isHermitian.eigenvectorUnitary
  let a := x.isHermitian.eigenvalues
  have e : D (fun i => a i + r) = D a + r • (1 : CMat E) := by
    ext i j
    by_cases ij : i = j <;> simp [ij,D,Complex.real_smul]
  change X + r • 1 = U.val * D (fun i => a i + r) * U.valᴴ
  rw [e,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,right,
    ← show X = U.val * D a * U.valᴴ from spec x.isHermitian]

theorem shiftLog (x : X.PosSemidef) (h : 0 < r) :
    logSupport (shiftPositive x h).posSemidef =
      cfc (resolventLog r) X + Real.log r • (1 : CMat E) := by
  have k := (shiftPositive x h).isHermitian
  have e := spectralCongr k.eigenvectorUnitary x.isHermitian.eigenvectorUnitary
    k.eigenvalues (fun i => x.isHermitian.eigenvalues i + r)
    ((spec k).symm.trans (shiftSpec x r)) Real.log
  have a := cfc_const_add (Real.log r) (resolventLog r) X
    (resolventCont h).continuousOn x.isHermitian.isSelfAdjoint
  rw [Algebra.algebraMap_eq_smul_one,add_comm] at a
  rw [← a,x.isHermitian.cfc_eq]
  refine e.trans ?_
  change inBasis _ _ = inBasis x.isHermitian.eigenvectorUnitary
    (fun i => Real.log r + resolventLog r (x.isHermitian.eigenvalues i))
  congr 1
  ext i
  simp [resolventLog,max_eq_right (x.eigenvalues_nonneg i)]

def shiftedD (x : X.PosSemidef) (y : Y.PosSemidef) (h : 0 < r) :=
  relative (shiftPositive x h).posSemidef (shiftPositive y h).posSemidef

theorem shiftExpand (x : X.PosSemidef) (y : Y.PosSemidef) (h : 0 < r) :
    shiftedD x y h =
      (X * cfc (resolventLog r) X).trace.re - (X * cfc (resolventLog r) Y).trace.re +
      r * (cfc (resolventLog r) X).trace.re - r * (cfc (resolventLog r) Y).trace.re -
      X.trace.re + Y.trace.re := by
  rw [shiftedD,relative,← selfTerm (shiftPositive x h).posSemidef,shiftLog x h,shiftLog y h]
  simp only [shiftI,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,trace_add,
    trace_smul,Complex.add_re,Complex.smul_re,smul_eq_mul]
  ring

end SignalRead.Extension
