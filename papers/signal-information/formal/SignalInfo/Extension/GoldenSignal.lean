import SignalInfo.Extension.GoldenMask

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

theorem signalZero (R : Ensemble n E) (hp : ∀ i, 0 < p i) (i : Fin n × E)
    (e : fibreWeight R.weights i = 0) : R.density p i i = 0 := by
  rcases i with ⟨i,v⟩
  simp [R.diagonal hp,show R.weights i v = 0 from e]

/-- Cutting the polar contractions leaves every term in the Gram pairing
unchanged, even when the spectra have different zero sets. -/
theorem goldenEnergy (hp : ∀ i, 0 < p i) (k : K.IsHermitian)
    (off : Off K) (u : PolarEdges R p U) :
    let v := fibreWeight R.weights
    let T := flat (coupled K (cutEdges R.weights U))
    vNEntropy (R.density_pos p).isHermitian +
      (∑ i, (R.density p i i).re * Real.log (v i)) + (R.density p * T).trace.re =
        R.chi hp + price p (fidelities R) K := by
  intro v T
  have diag (i : Fin n) : (blk (R.density p) i i).trace.re = p i := by
    simp only [Matrix.trace,diag_apply,blk,of_apply,Complex.re_sum,R.diagonal hp,
      Complex.ofReal_re,← Finset.mul_sum,R.normalized,mul_one]
  have pay : (R.density p * flat (coupled K U)).trace.re = price p (fidelities R) K :=
    le_antisymm (reversePayment diag k off u.one (fun i j ne => (u.tight i j ne).le))
      (payment diag k off u.one (fun i j ne => (u.tight i j ne).ge))
  have b (A : CMat (Fin n × E)) :
      (restrictQ v (R.density p) * restrictQ v A).trace = (R.density p * A).trace := by
    rw [pairingQ,← show R.density p = includeQ v * restrictQ v (R.density p) * (includeQ v)ᴴ
      from supported (R.density_pos p) v (signalZero R hp)]
  rw [← b T]
  unfold T v
  rw [cutSame _ u.one,b,pay,R.split hp]
  simp only [Fintype.sum_prod_type,R.diagonal hp,Complex.ofReal_re,mul_assoc,
    ← Finset.mul_sum,fibreWeight]

variable [NeZero n] [Nonempty E]

/-- The whole chain on the compressed matrices in Theorem 7, for any
choice of polar contractions and any admissible real multiplier. -/
theorem goldenBound (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (k : K.IsHermitian) (off : Off K) (u : PolarEdges R p U) :
    let v := fibreWeight R.weights
    let A := restrictQ v (flat (coupled K U))
    let B := supportLog v
    R.chi hp + price p (fidelities R) K ≤ Real.log (Z (A+B)) ∧
      Z (A+B) ≤ (exp ℝ A * exp ℝ B).trace.re ∧
      (exp ℝ A * exp ℝ B).trace.re ≤ (exp ℝ K).trace := by
  dsimp only
  rw [← cutSame R.weights u.one K]
  haveI : Nonempty (Live (fibreWeight R.weights)) := hasSupport R
  have pos : ∀ z, 0 ≤ fibreWeight R.weights z := fun _ => R.wt _ _
  have s := cutPreserves R.weights U K
  obtain ⟨a,b⟩ := goldenChain (R.density_pos p) (R.mass hp sp) pos (signalZero R hp)
    (coupled_hermitian k (cutAdj _ u.adj)) s
  rw [weightedTrace pos s,← goldenEnergy hp k off u]
  exact ⟨a,b,SignalRead.partition R.weights R.wt R.normalized off
    (cutOne _ _) (cutSmall _ u.small)⟩

end SignalRead.Extension
