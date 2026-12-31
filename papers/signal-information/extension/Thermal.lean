import Frontiers.Extension.CompleteOpt
import Frontiers.signal_information.extensions.PartialGraph

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology InformationGraph
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

variable {A B : RMat (Fin n)}

theorem realExpInj (a : A.IsHermitian) (b : B.IsHermitian)
    (e : exp ℝ A = exp ℝ B) : A = B := by
  have t : exp ℝ (toComplex A) = exp ℝ (toComplex B) := by rw [← complexExp,← complexExp,e]
  have u : toComplex A = toComplex B := by
    have k {X Y : CMat (Fin n)} (x : X.PosDef) (y : Y.PosDef) (z : X = Y) :
        logState x = logState y := by subst Y; rfl
    exact (logExp (toComplex_isHermitian a)).symm.trans
      ((k (expDef (toComplex_isHermitian a)) (expDef (toComplex_isHermitian b)) t).trans
        (logExp (toComplex_isHermitian b)))
  ext i j
  exact Complex.ofReal_inj.mp (congrFun (congrFun u i) j)

theorem realExpPD (a : A.IsHermitian) : (exp ℝ A).PosDef := by
  let B := (1/2:ℝ) • A
  have e : B+B = A := by unfold B; rw [← add_smul]; norm_num
  have b : (exp ℝ B)ᴴ = exp ℝ B := (IsSelfAdjoint.smul (by simp [IsSelfAdjoint])
    a.isSelfAdjoint : IsSelfAdjoint B).exp ℝ
  have p := posSemidef_conjTranspose_mul_self (exp ℝ B)
  rw [b,← exp_add_of_commute (Commute.refl B),e] at p
  exact p.posDef_iff_isUnit.mpr (isUnit_exp ℝ A)

theorem realExpNN (off : Off A) (i j : Fin n) : 0 ≤ exp ℝ A i j := by
  obtain ⟨s,f⟩ := shifted A
  have m (i j) : 0 ≤ (A+s • 1) i j := f i j (or_iff_not_imp_right.mpr (off i j))
  have t := (norm_nonneg _).trans (matrix_exp_entry_le 0 (A + s • 1) (fun i j => by simpa using m i j) i j)
  rw [translated,Matrix.smul_apply,smul_eq_mul] at t
  exact nonneg_of_mul_nonneg_right t (Real.exp_pos _)

def logZr (A : RMat (Fin n)) := Real.log (exp ℝ A).trace
def thermal (A : RMat (Fin n)) := (exp ℝ A).trace⁻¹ • exp ℝ A
def centered (A : RMat (Fin n)) := A + (-logZr A) • (1 : RMat (Fin n))

theorem centeredHerm (a : A.IsHermitian) : (centered A).IsHermitian :=
  a.add (by simp [IsHermitian])

variable [NeZero n]

theorem thermalExp (a : A.IsHermitian) : exp ℝ (centered A) = thermal A := by
  rw [centered,translated,Real.exp_neg,logZr,Real.exp_log (realExpPD a).trace_pos,thermal]

theorem thermalPD (a : A.IsHermitian) : (thermal A).PosDef :=
  (thermalExp a) ▸ realExpPD (centeredHerm a)

theorem thermalMass (a : A.IsHermitian) : (thermal A).trace = 1 := by
  rw [thermal,trace_smul,smul_eq_mul,inv_mul_cancel₀ (realExpPD a).trace_pos.ne']

theorem thermalLog (a : A.IsHermitian) :
    matLog (thermalPD a).isHermitian = centered A :=
  realExpInj (matLog_isHermitian _) (centeredHerm a)
    ((exp_matLog _ (thermalPD a).eigenvalues_pos).trans (thermalExp a).symm)

theorem thermalValue (a : A.IsHermitian) :
    seriesEntropy (thermal A) + (thermal A * A).trace = logZr A := by
  have e := logPair (thermalPD a).posSemidef (thermalMass a)
  rw [thermalLog a,centered,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
    trace_add,trace_smul,thermalMass a,smul_eq_mul,mul_one] at e
  linarith

theorem strictThermal (a : A.IsHermitian) (g : G.PosSemidef) (t : G.trace = 1)
    (ne : G ≠ thermal A) : seriesEntropy G + (G*A).trace < logZr A := by
  apply lt_of_le_of_ne (realVar g t a)
  intro e
  apply ne
  refine (realContact g t (centeredHerm a) (by rw [thermalExp a,thermalMass a]) ?_).trans
    (thermalExp a)
  rw [centered,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,trace_add,trace_smul,t,
    smul_eq_mul,mul_one,logZr]
  linarith

theorem logZderiv (a : A.IsHermitian) (t : ℝ) :
    HasDerivAt (fun s : ℝ => logZr (s • A)) (thermal (t • A) * A).trace t := by
  let L := (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap
  have k : HasDerivAt (fun s : ℝ => (exp ℝ (s • A)).trace) (exp ℝ (t • A)*A).trace t :=
    L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const A t)
  have h : (t • A).IsHermitian := by rw [IsHermitian,conjTranspose_smul,star_trivial,a.eq]
  rw [thermal,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_comm,← div_eq_mul_inv]
  exact k.log (realExpPD h).trace_pos.ne'

end SignalRead.Extension
