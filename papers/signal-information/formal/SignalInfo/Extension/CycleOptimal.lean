import SignalInfo.Extension.Four

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

theorem tanhChoose {c : ℝ} (h : 0 < c) (l : c < 1) :
    ∃ t : ℝ, 0 < t ∧ Real.tanh t = c := by
  have r := sub_pos.mpr l
  have b : 1 < (1+c)/(1-c) := (one_lt_div r).mpr (by linarith)
  let t := Real.log ((1+c)/(1-c))/2
  refine ⟨t,half_pos (Real.log_pos b),?_⟩
  have e : Real.exp t * Real.exp t = (1+c)/(1-c) := by
    rw [← Real.exp_add,show t+t = Real.log ((1+c)/(1-c)) by unfold t; ring,
      Real.exp_log (by linarith)]
  rw [Real.tanh_eq_sinh_div_cosh,div_eq_iff (Real.cosh_pos _).ne',Real.sinh_eq,Real.cosh_eq,
    Real.exp_neg]
  apply mul_left_cancel₀ (Real.exp_pos t).ne'
  have w := mul_inv_cancel₀ (Real.exp_pos t).ne'
  linarith only [w,congrArg (c * ·) w,(eq_div_iff r.ne').mp e]

theorem fannesGibbs_trace (b : ℝ) : (fannesGibbs b).trace = 1 := by
  simp [fannesGibbs,unsignedC4,oppC4,Matrix.trace,Matrix.diag,Fin.sum_univ_four]
  ring

theorem cycleThermal (t : ℝ) :
    (exp ℝ (t • unsignedC4)).trace = 4*Real.cosh t^2 ∧
    thermal (t • unsignedC4) = fannesGibbs (Real.tanh t) := by
  have m : (exp ℝ (t • unsignedC4)).trace = 4*Real.cosh t^2 := by
    rw [fourHeat,trace_smul,smul_eq_mul,fannesGibbs_trace,mul_one]
  refine ⟨m,?_⟩
  have := Real.cosh_pos t
  rw [thermal,m,fourHeat,smul_smul,inv_mul_cancel₀ (by positivity),one_smul]

def fourFloor (b : ℝ) (i j : Fin 4) := b * unsignedC4 i j

theorem cycleEntries (b : ℝ) (i j : Fin 4) (ne : i ≠ j) :
    (unsignedC4 i j = 1 ∧ fannesGibbs b i j = b/4) ∨
    (unsignedC4 i j = 0 ∧ fannesGibbs b i j = b^2/4) := by
  fin_cases i <;> fin_cases j <;> simp [unsignedC4,fannesGibbs,oppC4] at ne ⊢ <;> ring

theorem cycleOptimal {b : ℝ} (l : 0 < b) (h : b < 1) :
    let G := fannesGibbs b
    G ∈ Feasible (uniform 4) (fourFloor b) ∧
    (∀ A ∈ Feasible (uniform 4) (fourFloor b), seriesEntropy A ≤ seriesEntropy G) ∧
    seriesEntropy G = Real.log 4 - ((1+b)*Real.log (1+b)+(1-b)*Real.log (1-b)) := by
  intro G
  obtain ⟨t,p,e⟩ := tanhChoose l h
  have s : unsignedC4.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have a : (t • unsignedC4).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,star_trivial,s.eq]
  have y : thermal (t • unsignedC4) = G := by rw [(cycleThermal t).2,e]
  have pd : G.PosDef := y ▸ thermalPD a
  have log (i j : Fin 4) (ne : i ≠ j) :
      matLog pd.isHermitian i j = t * unsignedC4 i j := by
    have w : ∀ (B : RMat (Fin 4)) (r : B.PosDef), thermal (t • unsignedC4) = B →
        matLog r.isHermitian i j = t * unsignedC4 i j := by
      rintro _ _ rfl
      rw [thermalLog a]; simp [centered,ne]
    exact w G pd y
  have diag (i : Fin 4) : G i i = uniform 4 i := by
    fin_cases i <;> simp [G,fannesGibbs,unsignedC4,oppC4,uniform]
  have f : G ∈ Feasible (uniform 4) (fourFloor b) := by
    refine ⟨pd.posSemidef,diag,?_⟩
    intro i j ne
    unfold G fourFloor uniform
    rw [Real.sqrt_mul_self (by positivity)]
    rcases cycleEntries b i j ne with ⟨z,k⟩|⟨z,k⟩ <;> rw [z,k] <;> push_cast <;> nlinarith
  refine ⟨f,certify uniformPos uniformSum f pd ?_ ?_,?_⟩
  · intro i j ne
    rw [log i j ne]
    rcases cycleEntries b i j ne with ⟨z,_⟩|⟨z,_⟩ <;> simp [z,p.le]
  · intro i j ne
    rw [log i j ne]
    unfold G uniform fourFloor
    rw [Real.sqrt_mul_self (by positivity)]
    rcases cycleEntries b i j ne with ⟨z,k⟩|⟨z,k⟩ <;> rw [z,k] <;> push_cast <;> ring
  have v := thermalValue a
  rw [y,logZr,(cycleThermal t).1] at v
  have r : (G * (t • unsignedC4)).trace = 2 * t * b := by
    simp [G, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
      fannesGibbs,unsignedC4,oppC4]
    ring
  have cp := Real.cosh_pos t
  have j : 1 + b = Real.exp t / Real.cosh t := by
    rw [← e,Real.tanh_eq_sinh_div_cosh]
    field_simp
    rw [Real.cosh_eq,Real.sinh_eq]
    ring
  have k : 1 - b = Real.exp (-t) / Real.cosh t := by
    rw [← e,Real.tanh_eq_sinh_div_cosh]
    field_simp
    rw [Real.cosh_eq,Real.sinh_eq]
    ring
  rw [r,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at v
  rw [show Real.log (1+b) = t-Real.log (Real.cosh t) by
        rw [j,Real.log_div (by positivity) cp.ne',Real.log_exp],
      show Real.log (1-b) = -t-Real.log (Real.cosh t) by
        rw [k,Real.log_div (by positivity) cp.ne',Real.log_exp]]
  push_cast at v
  linarith only [v]

end SignalRead.Extension
