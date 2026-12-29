import SignalInfo.Extension.GoldenOptimal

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

/-- Theorem 7(b) with the Golden--Thompson partition estimate. The
commutator of the two half-exponentials is controlled by the third term
alone. Both matrices in that commutator act on the actual support. -/
theorem goldenDeficiency [NeZero n] [Nonempty E] (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (sym : ∀ i j, c i j = c j i) (lt : ∀ i j, i ≠ j → c i j < 1)
    (g : G ∈ Feasible p c) (best : ∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G)
    (R : Ensemble n E) (ob : obeys R c) (U : Blocks (Fin n) E) (u : PolarEdges R p U) :
    let K := matLog g.1.isHermitian
    let v := fibreWeight R.weights
    let A := restrictQ v (flat (coupled K U))
    let B := supportLog v
    let H := A+B
    let X := exp ℝ ((2:ℝ)⁻¹ • A)
    let Y := exp ℝ ((2:ℝ)⁻¹ • B)
    let a := (R.density_pos p).conjTranspose_mul_mul_same (includeQ v)
    let h := (restrictSelfAdjoint v (coupled_hermitian
      (matLog_isHermitian g.1.isHermitian) u.adj)).add (supportLogHerm v)
    let d := relative a (omegaPD h).posSemidef
    (0 < Z H ∧ Z H ≤ 1) ∧ (omegaState H).trace = 1 ∧
    (∀ i j, i ≠ j → 0 ≤ edgeGap p c K R i j) ∧ 0 ≤ d ∧ 0 ≤ -Real.log (Z H) ∧
    hsSquare (X*Y-Y*X)/2 ≤ 1-Z H ∧ 1-Z H ≤ -Real.log (Z H) ∧
    seriesEntropy G - R.chi hp =
      (∑ i, ∑ j, if i < j then edgeGap p c K R i j else 0) + d - Real.log (Z H) := by
  intro K v A B H X Y a h d
  haveI : Nonempty (Live v) := hasSupport R
  obtain ⟨pos,off,tight,_⟩ := maximizer_kkt hp sp sym lt g best
  have k : K.IsHermitian := matLog_isHermitian _
  have tr : (exp ℝ K).trace = 1 := by unfold K; rw [exp_matLog _ pos,tr_one sp g]
  have b : Z H ≤ 1 := ((goldenBound hp sp k off u).2.1.trans
    (goldenBound hp sp k off u).2.2).trans_eq tr
  have f := goldenShortfall hp sp k off tr ob u
  obtain ⟨nn,id⟩ := gibbsRemainder a
    (supportedMass (R.density_pos p) (R.mass hp sp) (signalZero R hp)) h
  refine ⟨⟨Zpos h,b⟩,omegaTr h,?_,nn,neg_nonneg.mpr (Real.log_nonpos (Zpos h).le b),
    f.1,f.2.1,?_⟩
  · intro i j ne
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (off i j ne))
      (Real.sqrt_nonneg _)) (sub_nonneg.mpr (ob i j ne))
  have energy : vNEntropy a.isHermitian + (restrictQ v (R.density p) * H).trace.re =
      R.chi hp + price p (fidelities R) K := by
    unfold H A
    rw [← cutSame R.weights u.one K]
    exact (supportEnergy (R.density_pos p) (signalZero R hp) _).trans (goldenEnergy hp k off u)
  have e : cert p c K = seriesEntropy G := exact_price g sp pos tight
  rw [cert,tr,Real.log_one] at e
  change d = Real.log (Z H) - vNEntropy a.isHermitian -
    (restrictQ v (R.density p) * H).trace.re at id
  rw [← priceGap k sym]
  linarith only [id,energy,e]

end SignalRead.Extension
