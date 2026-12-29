import SignalInfo.Extension.ShiftBound

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open scoped InnerProductSpace
open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {b : HilbertBasis ℕ ℂ H} {p : Fin n → ℝ}

def averageState (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (R : Fin n → State b) : State b where
  op := opMix p (fun i => (R i).op)
  pos := opMixPos hp (fun i => (R i).pos)
  mass := by
    have t := hasSum_sum (s := univ) (fun i _ => (R i).mass.mul_left (p i))
    simp only [mul_one,sp] at t
    refine t.congr_fun fun a => ?_
    simp only [opMix,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,inner_sum,
      Complex.re_sum]
    exact sum_congr rfl fun i _ => by rw [← Complex.coe_smul,inner_smul_right]; simp

theorem cornerPSD (X : State b) (m : ℕ) : (cornerOp b X.op m).PosSemidef :=
  sectionPos X.pos _

def shiftCut (X Y : State b) (r : ℝ) (m : ℕ) :=
  regularD (cornerPSD X m) (cornerPSD Y m) r

theorem shiftMono (X Y : State b) {r : ℝ} (h : 0 < r) : Monotone (shiftCut X Y r) := by
  intro d m l
  have restrict (Z : State b) : shiftI r (cornerOp b Z.op d) =
      (inc d m)ᴴ * shiftI r (cornerOp b Z.op m) * inc d m := by
    rw [shiftI,shiftI,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,incIso l]
    exact congrArg (· + r • (1 : CMat (Fin d))) (restrictCorner l (coordinates Z))
  have ker (k : ℕ) (v : Fin k → ℂ) (e : shiftI r (cornerOp b Y.op k) *ᵥ v = 0) :
      shiftI r (cornerOp b X.op k) *ᵥ v = 0 := by
    by_cases a : v = 0
    · simp [a]
    have t := (shiftPositive (cornerPSD Y k) h).2 v a
    rw [e,dotProduct_zero] at t
    exact (lt_irrefl _ t).elim
  simp only [shiftCut,regularD,dif_pos h,shiftedD]
  exact compression _ _ _ _ (incIso l) (restrict X) (restrict Y) (ker m) (ker d)

theorem cornerMass (X : State b) :
    Tendsto (fun m => (cornerOp b X.op m).trace.re) atTop (𝓝 1) := by
  simpa only [Matrix.trace,Complex.re_sum,cornerOp,sectionOf,Matrix.diag_apply,Matrix.of_apply,
    Finset.sum_range] using X.mass.tendsto_sum_nat

end SignalRead.Extension
