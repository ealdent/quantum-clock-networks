import SignalInfo.Extension.Optimality

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- The columns A_i[:,a] are unnormalized pure signals. Distinct copy
indices are orthogonal across *all* labels. For one index the Gram
matrix in a component is the ideal Gram matrix times the probability
of that copy. This is the joint Gram formulation of the tensor form. -/
def Copies (R : Ensemble n E) (p : Fin n → ℝ) (G : RMat (Fin n)) : Prop :=
  ∃ (A : Fin n → CMat E) (q : Fin n → E → ℝ),
    (∀ i, A i * (A i)ᴴ = R.state i) ∧
    (∀ i a, 0 ≤ q i a) ∧ (∀ i, ∑ a, q i a = 1) ∧
    (∀ i j, G i j ≠ 0 → q i = q j) ∧
    ∀ i j, Real.sqrt (p i * p j) • ((A i)ᴴ * A j) = G i j • D (q j)

variable {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ} {G : RMat (Fin n)}

theorem necessary [NeZero n] [Nonempty E] (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (sym : ∀ i j, c i j = c j i) (lt : ∀ i j, i ≠ j → c i j < 1)
    (g : G ∈ Feasible p c) (best : ∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G)
    (R : Ensemble n E) (ob : obeys R c) (eq : R.chi hp = seriesEntropy G) : Copies R p G := by
  obtain ⟨pos,off,tight,_⟩ := maximizer_kkt hp sp sym lt g best
  have k := matLog_isHermitian g.1.isHermitian
  have e := exp_matLog _ pos
  obtain ⟨U,u,h⟩ := optimalBlocks hp sp k off (by rw [e,tr_one sp g]) ob
    (eq.trans (exact_price g sp pos tight).symm)
  obtain ⟨V,r,s,t⟩ := alignBlocks hp k off e g.2.1 u h
  refine ⟨fun i => R.amp i * (V i).val,fun i => R.weights (r i),?_,
    fun i => R.wt _,fun i => R.normalized _,fun i j ne => congrArg _ (s i j ne),?_⟩
  · intro i
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (V i).val,
      right,Matrix.mul_one,R.output]
  intro i j
  have a := t i j
  rw [R.inter hp,Matrix.mul_smul,Matrix.smul_mul] at a
  rw [conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using a

end SignalRead.Extension
