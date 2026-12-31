import SignalInfo.Extension.Transitive

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

theorem expDiagR (x : Fin n → ℝ) :
    exp ℝ (diagonal x) = diagonal (fun i => Real.exp (x i)) := by
  have e (v : Fin n → ℝ) : toComplex (diagonal v) = D v := by
    ext i j; by_cases k : i = j <;> simp [toComplex,k,D]
  have z := complexExp (diagonal x)
  rw [e,exponential,← e] at z
  ext i j
  exact Complex.ofReal_inj.mp (congrFun (congrFun z i) j)

def oppC4 : RMat (Fin 4) :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

def fannesGibbs (b : ℝ) : RMat (Fin 4) :=
  (1/4 : ℝ) • ((1 : RMat (Fin 4)) + b • unsignedC4 + b^2 • oppC4)

def fourFrame : RMat (Fin 4) := (1/2:ℝ) •
  !![1,1,1,1; 1,-1,1,-1; 1,1,-1,-1; 1,-1,-1,1]

set_option maxHeartbeats 1200000 in
theorem frameInv : fourFrame * fourFrame = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [fourFrame,Fin.sum_univ_four] <;> ring

set_option maxHeartbeats 1800000 in
theorem fourBasis (a b c : ℝ) :
    fourFrame * diagonal ![a,b,c,c] * fourFrame =
      ((a+b+2*c)/4) • (1 : RMat (Fin 4)) + ((a-b)/4) • unsignedC4 +
        ((a+b-2*c)/4) • oppC4 := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp [fourFrame,Fin.sum_univ_four,unsignedC4,oppC4] <;> ring

theorem fourHeat (t : ℝ) :
    exp ℝ (t • unsignedC4) =
     (4*Real.cosh t^2) • fannesGibbs (Real.tanh t) := by
  let W : (RMat (Fin 4))ˣ := ⟨fourFrame,fourFrame,frameInv,frameInv⟩
  have s := fourBasis (2*t) (-(2*t)) 0
  rw [show (2*t+ -(2*t)+2*0)/4=0 by ring,show (2*t- -(2*t))/4=t by ring,
    show (2*t+ -(2*t)-2*0)/4=0 by ring,zero_smul,zero_add,zero_smul,add_zero] at s
  rw [← s]
  change exp ℝ (W.val * _ * (↑(W⁻¹) : RMat (Fin 4))) = _
  rw [exp_units_conj,expDiagR]
  have e : (fun i => Real.exp (![2*t,-(2*t),0,0] i)) =
      ![Real.exp (2*t),Real.exp (-(2*t)),1,1] := by
    funext i; fin_cases i <;> simp
  rw [e]
  change fourFrame * _ * fourFrame = _
  rw [fourBasis,fannesGibbs,smul_smul,smul_add,smul_add,smul_smul,smul_smul]
  have v : Real.exp (2*t) = (Real.exp t)^2 := by rw [two_mul,Real.exp_add,sq]
  have w : Real.exp (-(2*t)) = (Real.exp (-t))^2 := by rw [two_mul,neg_add,Real.exp_add,sq]
  have z : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have l := (Real.cosh_pos t).ne'
  rw [v,w,Real.tanh_eq_sinh_div_cosh,
    show 4*Real.cosh t^2*(1/4)*(Real.sinh t/Real.cosh t) = Real.cosh t*Real.sinh t by field_simp,
    show 4*Real.cosh t^2*(1/4)*(Real.sinh t/Real.cosh t)^2 = Real.sinh t^2 by field_simp,
    Real.cosh_eq,Real.sinh_eq]
  congr 2 <;> congr 1 <;> nlinarith

end SignalRead.Extension
