import SignalInfo.Extension.GoldenSupport

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {E : Type} [Fintype E] [DecidableEq E]

variable {T X : CMat E} {q : E → ℝ}

/-- Lift an operator commuting with the compressed Hamiltonian back to the
ambient space. The unused directions play no role. -/
theorem liftCommutes (t : T.IsHermitian)
    (s : T * includeQ q = includeQ q * restrictQ q T)
    {C : CMat (Live q)} (h : Commute (restrictQ q T) C) :
    Commute T (includeQ q * C * (includeQ q)ᴴ) := by
  have a := congrArg Matrix.conjTranspose s
  rw [conjTranspose_mul,conjTranspose_mul,t.eq,(restrictSelfAdjoint q t).eq] at a
  unfold Commute SemiconjBy
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,s,Matrix.mul_assoc _ (restrictQ q T),
    h.eq,← Matrix.mul_assoc,Matrix.mul_assoc _ (restrictQ q T),← a,← Matrix.mul_assoc]

theorem weightedTrace (p : ∀ i, 0 ≤ q i)
    (s : T * includeQ q = includeQ q * restrictQ q T) :
    (exp ℝ (restrictQ q T) * exp ℝ (supportLog q)).trace.re =
      ∑ i, q i * (exp ℝ T i i).re := by
  have b : restrictQ q (exp ℝ T) = exp ℝ (restrictQ q T) := by
    rw [restrictQ,Matrix.mul_assoc,intertwineExp s,← Matrix.mul_assoc,includeIso,Matrix.one_mul]
  rw [trace_mul_comm,← b,pairingQ,paddedRef q p]
  simp [Matrix.trace,D,Complex.re_sum]

theorem weightedCommutation (p : ∀ i, 0 ≤ q i) (t : T.IsHermitian)
    (s : T * includeQ q = includeQ q * restrictQ q T)
    (h : Commute (restrictQ q T) (supportLog q)) : Commute T (D q) := by
  simpa only [paddedRef q p] using liftCommutes t s (h.exp_right ℝ)

theorem weightedProduct (p : ∀ i, 0 ≤ q i)
    (s : T * includeQ q = includeQ q * restrictQ q T)
    (h : Commute (restrictQ q T) (supportLog q)) :
    includeQ q * exp ℝ (restrictQ q T + supportLog q) * (includeQ q)ᴴ = exp ℝ T * D q := by
  rw [NormedSpace.exp_add_of_commute h,← Matrix.mul_assoc,← intertwineExp s,
    Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (includeQ q),paddedRef q p]

theorem supportedMass (x : X.PosSemidef) (tr : X.trace = 1)
    (z : ∀ i, q i = 0 → X i i = 0) : (restrictQ q X).trace = 1 := by
  rw [← traceQ q,show includeQ q * restrictQ q X * (includeQ q)ᴴ = X from
    (supported x q z).symm,tr]

theorem supportEnergy (x : X.PosSemidef) (z : ∀ i, q i = 0 → X i i = 0)
    (T : CMat E) :
    let a := x.conjTranspose_mul_mul_same (includeQ q)
    vNEntropy a.isHermitian + (restrictQ q X * (restrictQ q T + supportLog q)).trace.re =
      vNEntropy x.isHermitian + (∑ i, (X i i).re * Real.log (q i)) + (X * T).trace.re := by
  intro a
  have e : X = includeQ q * restrictQ q X * (includeQ q)ᴴ := supported x q z
  rw [← restrictSum,pairingQ,← e,Matrix.mul_add,trace_add,Complex.add_re,diagLog,
    ← entropyIso (includeIso q) a x.isHermitian e]
  ring

end SignalRead.Extension
