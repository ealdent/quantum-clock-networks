import SignalInfo.Extension.Slack

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable [Nonempty E] [NeZero n] {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)}

omit [Nonempty E] in
theorem hasSupport (R : Ensemble n E) :
    Nonempty {z : Fin n × E // R.weights z.1 z.2 ≠ 0} := by
  obtain ⟨a,_,h⟩ := exists_ne_zero_of_sum_ne_zero ((R.normalized 0).trans_ne one_ne_zero)
  exact ⟨⟨(0,a),h⟩⟩

/-- Theorem 7(b). In local eigenbases the index subtype removes precisely
the null directions. Both the Gibbs state and the exponential trace live
on this direct sum of supports, including for unequal signal ranks. -/
theorem deficiency (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (sym : ∀ i j, c i j = c j i) (lt : ∀ i j, i ≠ j → c i j < 1)
    (g : G ∈ Feasible p c) (best : ∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G)
    (R : Ensemble n E) (ob : obeys R c) (U : Blocks (Fin n) E) (u : PolarEdges R p U) :
    let K := matLog g.1.isHermitian
    let q := fun z : Fin n × E => R.weights z.1 z.2
    let T := flat (coupled K U)
    let H := restrictQ q (T + D (Real.log ∘ q))
    let a := (R.density_pos p).conjTranspose_mul_mul_same (includeQ q)
    let w := omegaPD (restrictHerm q (coupled_hermitian (matLog_isHermitian g.1.isHermitian) u.adj))
    let d := relative a w.posSemidef
    (0 < Z H ∧ Z H ≤ 1) ∧ (omegaState H).trace = 1 ∧
    (∀ i j, i ≠ j → 0 ≤ edgeGap p c K R i j) ∧ 0 ≤ d ∧ 0 ≤ -Real.log (Z H) ∧
    seriesEntropy G - R.chi hp =
      (∑ i, ∑ j, if i < j then edgeGap p c K R i j else 0) + d - Real.log (Z H) := by
  intro K q T H a w d
  haveI : Nonempty {i // q i ≠ 0} := hasSupport R
  obtain ⟨pos,off,tight,_⟩ := maximizer_kkt hp sp sym lt g best
  have k : K.IsHermitian := matLog_isHermitian _
  have t : T.IsHermitian := coupled_hermitian k u.adj
  have h : H.IsHermitian := restrictHerm q t
  have tr : (exp ℝ K).trace = 1 := (congrArg Matrix.trace (exp_matLog _ pos)) |>.trans (tr_one sp g)
  have b : Z H ≤ 1 := supportPartition q (fun i => R.wt _ _) t
    ((partition R.weights R.wt R.normalized off u.one u.small).trans_eq tr)
  have z (i : Fin n × E) (f : q i = 0) : R.density p i i = 0 := by
    rcases i with ⟨i,v⟩
    simp [R.diagonal hp,show R.weights i v = 0 from f]
  obtain ⟨nn,r⟩ := supportGap (R.density_pos p) (R.mass hp sp) q z t
  refine ⟨⟨Zpos h,b⟩,omegaTr h,?_,nn,neg_nonneg.mpr (Real.log_nonpos (Zpos h).le b),?_⟩
  · intro i j ne
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (off i j ne))
      (Real.sqrt_nonneg _)) (sub_nonneg.mpr (ob i j ne))
  have diag (i : Fin n) : (blk (R.density p) i i).trace.re = p i := by
    simp only [Matrix.trace,diag_apply,blk,of_apply,Complex.re_sum,R.diagonal hp,
      Complex.ofReal_re,← Finset.mul_sum,R.normalized,mul_one]
  have pay : (R.density p * T).trace.re = price p (fidelities R) K :=
    le_antisymm (reversePayment diag k off u.one (fun i j ne => (u.tight i j ne).le))
      (payment diag k off u.one (fun i j ne => (u.tight i j ne).ge))
  have e : cert p c K = seriesEntropy G := exact_price g sp pos tight
  rw [cert,tr,Real.log_one] at e
  simp only [Fintype.sum_prod_type,R.diagonal hp,Complex.ofReal_re,mul_assoc,
    ← Finset.mul_sum,q] at r
  rw [← priceGap k sym,R.split hp]
  unfold d H T w a q
  unfold T at pay r
  linarith only [r,pay,e]

end SignalRead.Extension
