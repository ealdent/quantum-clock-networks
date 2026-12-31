import SignalInfo.Extension.GoldenCompression

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {E : Type} [Fintype E] [DecidableEq E]

variable {T X : CMat E} {q : E → ℝ}

/-- The first two inequalities of (mixed-chain), on the actual support. -/
theorem goldenChain (x : X.PosSemidef) (tr : X.trace = 1)
    (p : ∀ i, 0 ≤ q i) (z : ∀ i, q i = 0 → X i i = 0) [Nonempty (Live q)]
    (t : T.IsHermitian) (s : T * includeQ q = includeQ q * restrictQ q T) :
    let H := restrictQ q T + supportLog q
    (vNEntropy x.isHermitian + (∑ i, (X i i).re * Real.log (q i)) + (X * T).trace.re ≤
      Real.log (Z H)) ∧
    Z H ≤ ∑ i, q i * (exp ℝ T i i).re := by
  rw [← supportEnergy x z,← weightedTrace p s]
  have a := restrictSelfAdjoint q t
  have b := supportLogHerm q
  exact ⟨upperGibbs (x.conjTranspose_mul_mul_same (includeQ q)) (supportedMass x tr z)
    (a.add b),goldenThompson a b⟩

/-- Saturation forces the compressed Gibbs state, commutation on the
support, and the product formula after zero extension. -/
theorem goldenTight (x : X.PosSemidef) (tr : X.trace = 1)
    (p : ∀ i, 0 ≤ q i) (z : ∀ i, q i = 0 → X i i = 0) [Nonempty (Live q)]
    (t : T.IsHermitian) (s : T * includeQ q = includeQ q * restrictQ q T)
    (b : ∑ i, q i * (exp ℝ T i i).re ≤ 1)
    (e : 0 ≤ vNEntropy x.isHermitian + (∑ i, (X i i).re * Real.log (q i)) +
      (X * T).trace.re) :
    let A := restrictQ q T
    let B := supportLog q
    Z (A+B) = 1 ∧ restrictQ q X = exp ℝ (A+B) ∧
      Commute A B ∧ Commute T (D q) ∧ X = exp ℝ T * D q := by
  intro A B
  have a := restrictSelfAdjoint q t
  have d := supportLogHerm q
  obtain ⟨f,g⟩ := goldenChain x tr p z t s
  have pos := Zpos (a.add d)
  have w : Z (A+B) = 1 := le_antisymm (g.trans b)
    ((Real.log_le_log_iff zero_lt_one pos).mp (by rw [Real.log_one]; exact e.trans f))
  have r : restrictQ q X = exp ℝ (A+B) := by
    apply goldenContact (x.conjTranspose_mul_mul_same (includeQ q)) (supportedMass x tr z)
      (a.add d) w
    rw [show Z (restrictQ q T + supportLog q) = 1 from w,Real.log_one] at f
    exact (supportEnergy x z T).trans (le_antisymm f e)
  have c : Commute A B := (goldenEquality a d).mp
    (by rw [weightedTrace p s]; exact le_antisymm g (b.trans_eq w.symm))
  refine ⟨w,r,c,weightedCommutation p t s c,?_⟩
  exact (show X = includeQ q * restrictQ q X * (includeQ q)ᴴ from supported x q z).trans
    (by rw [r]; exact weightedProduct p s c)

end SignalRead.Extension
