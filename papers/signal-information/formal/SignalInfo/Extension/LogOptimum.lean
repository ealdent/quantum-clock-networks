import SignalInfo.Extension.BasisTransfer

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open scoped InnerProductSpace
open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {b : HilbertBasis ℕ ℂ H} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}

/-- Holevo information computed directly by a common positive logarithm cutoff. -/
def logChi (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (R : Fin n → State b) :=
  limUnder (𝓝[>] (0 : ℝ)) fun r => ∑ i, p i * regTrace (R i) (averageState hp sp R) r

variable [NeZero n]

theorem logChiLimit (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (R : Fin n → State b) :
    Tendsto (fun r => ∑ i, p i * regTrace (R i) (averageState hp sp R) r)
      (𝓝[>] 0) (𝓝 (opChi hp (fun i => (R i).pos))) :=
  tendsto_finset_sum _ fun i _ => tendsto_const_nhds.mul (logTraceLimit hp sp R i)

theorem logChiEq (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (R : Fin n → State b) :
    logChi hp sp R = opChi hp (fun i => (R i).pos) :=
  (logChiLimit hp sp R).limUnder_eq

theorem logChi_rebase (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (R : Fin n → State b)
    (e : HilbertBasis ℕ ℂ H) :
    logChi hp sp (fun i => (R i).rebase e) = logChi hp sp R := by
  rw [logChiEq,logChiEq]

variable (b)

/-- Theorem 7(a) using only operator trace norms and logarithmic traces. -/
theorem logOptimum (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (sym : ∀ i j, c i j = c j i) (le : ∀ i j, i ≠ j → c i j ≤ 1) :
    ∃ G ∈ Feasible p c, (∀ A ∈ Feasible p c, seriesEntropy A ≤ seriesEntropy G) ∧
      IsGreatest {s : ℝ | ∃ R : Fin n → State b, operatorFeasible b R c ∧
        logChi hp sp R = s} (seriesEntropy G) ∧
      ∃ (x : Vectors n n) (u : SignalLab.Units x), (∀ i a, (x i a).im = 0) ∧
        operatorFeasible b (embedPure b u) c ∧
        logChi hp sp (embedPure b u) = seriesEntropy G := by
  simp_rw [logChiEq]
  exact operatorOptimum b hp sp sym le

theorem logReplacement (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (R : Fin n → State b) :
    ∃ (x : Vectors n n) (u : SignalLab.Units x), (∀ i a, (x i a).im = 0) ∧
      (∀ i j, traceRoot (R i) (R j) ≤ fidelities (pureSignals u) i j) ∧
      logChi hp sp R ≤ (pureSignals u).chi hp := by
  rw [logChiEq]
  exact operatorReplacement b hp sp R

end SignalRead.Extension
