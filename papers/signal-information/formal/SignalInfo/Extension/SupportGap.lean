import SignalInfo.Extension.Remainder

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

def restrictQ (q : E → ℝ) (A : CMat E) := (includeQ q)ᴴ * A * includeQ q

theorem diagLog (X : CMat E) (q : E → ℝ) :
    (X * D (Real.log ∘ q)).trace.re = ∑ i, (X i i).re * Real.log (q i) := by
  simp [D,Matrix.trace,Complex.re_sum]

theorem pairingQ (q : E → ℝ) (X : CMat {i // q i ≠ 0}) (A : CMat E) :
    (X * restrictQ q A).trace = ((includeQ q * X * (includeQ q)ᴴ) * A).trace := by
  simp only [restrictQ,Matrix.mul_assoc]
  rw [trace_mul_comm (includeQ q)]
  simp only [Matrix.mul_assoc]

theorem traceQ (q : E → ℝ) (X : CMat {i // q i ≠ 0}) :
    (includeQ q * X * (includeQ q)ᴴ).trace = X.trace := by
  rw [trace_mul_cycle,includeIso,Matrix.one_mul]

theorem restrictHerm (q : E → ℝ) {T : CMat E} (t : T.IsHermitian) :
    (restrictQ q (T + D (Real.log ∘ q))).IsHermitian := by
  unfold restrictQ IsHermitian
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    (t.add (ds _)).eq,Matrix.mul_assoc]

/-- The normalized Gibbs state on the support can be tested in the
ambient measured Gibbs bound by zero extension. -/
theorem supportPartition (q : E → ℝ) (hq : ∀ i, 0 ≤ q i) [Nonempty {i // q i ≠ 0}]
    {T : CMat E} (t : T.IsHermitian) (b : ∑ i, q i * (exp ℝ T i i).re ≤ 1) :
    Z (restrictQ q (T + D (Real.log ∘ q))) ≤ 1 := by
  have h := restrictHerm q t
  obtain ⟨X,x,tr,e⟩ := attainGibbs h
  let Y := includeQ q * X * (includeQ q)ᴴ
  have y : Y.PosSemidef := x.posSemidef.mul_mul_conjTranspose_same _
  have z (i : E) (a : q i = 0) : Y i i = 0 := by
    have f (k : {i // q i ≠ 0}) : i ≠ k.val := fun g => k.property (g ▸ a)
    simp [Y,includeQ,Matrix.mul_apply,f]
  have g := gibbs y ((traceQ q X).trans tr) t q hq z zero_lt_one b
  rw [pairingQ,Matrix.mul_add,trace_add,Complex.add_re,diagLog] at e
  rw [entropyIso (includeIso q) x.posSemidef y.isHermitian rfl] at g
  apply (Real.log_le_log_iff (Zpos h) zero_lt_one).mp
  rw [e]
  unfold Y at g
  linarith

theorem supportGap {X T : CMat E} (x : X.PosSemidef) (tr : X.trace = 1)
    (q : E → ℝ) (z : ∀ i, q i = 0 → X i i = 0) [Nonempty {i // q i ≠ 0}]
    (t : T.IsHermitian) :
    let H := restrictQ q (T + D (Real.log ∘ q))
    let d := relative (x.conjTranspose_mul_mul_same (includeQ q))
      (omegaPD (restrictHerm q t)).posSemidef
    0 ≤ d ∧ d - Real.log (Z H) = -(vNEntropy x.isHermitian +
      (∑ i, (X i i).re * Real.log (q i)) + (X * T).trace.re) := by
  have e := supported x q z
  have a : (restrictQ q X).PosSemidef := x.conjTranspose_mul_mul_same _
  have m : (restrictQ q X).trace = 1 := by rw [← traceQ q,show
    includeQ q * restrictQ q X * (includeQ q)ᴴ = X from e.symm,tr]
  obtain ⟨p,b⟩ := gibbsRemainder a m (restrictHerm q t)
  rw [pairingQ,show includeQ q * restrictQ q X * (includeQ q)ᴴ = X from e.symm,
    Matrix.mul_add,trace_add,Complex.add_re,diagLog,← entropyIso (includeIso q) a x.isHermitian e] at b
  refine ⟨p,?_⟩
  rw [b]
  ring

end SignalRead.Extension
