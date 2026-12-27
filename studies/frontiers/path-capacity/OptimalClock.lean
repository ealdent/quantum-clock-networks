import Frontiers.path_capacity.extensions.StationaryEquality

/-! Construct the optimizer at every short-window budget, including the constant clock at zero. -/
namespace PathClock.Clock
open Real Matrix Finset SignalInfo SignalRead PathMoments MeasureTheory
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} (C : Clock d)

open PathQubit
def share (L : ℝ) := (1 - rad (width L))/2
theorem portions (L : ℝ) : share L ∈ Set.Icc (0:ℝ) 1 := by
  have a : rad (width L) ≤ 1 := sqrt_le_one.mpr
    (sub_le_self _ (by unfold width;positivity))
  have b : 0 ≤ rad (width L) := Real.sqrt_nonneg _
  unfold share
  exact ⟨by linarith,by linarith⟩

def pairClock (L : ℝ) : Clock 2 where
  energy := ![0,π]
  p := ![1-share L,share L]
  pos i := by
    fin_cases i
    · exact sub_nonneg.mpr (portions L).2
    exact (portions L).1
  total := by simp [Fin.sum_univ_two]

variable (L : ℝ)

theorem pair_spread (lo : 0 ≤ L) (hi : L ≤ π/2) : (pairClock L).spread = L := by
  have b := (width_in lo hi).2
  have p : (1-share L) * share L = (L/π)^2 := by
    have m : rad (width L)^2 = 1-width L := Real.sq_sqrt (sub_nonneg.mpr b)
    unfold share
    nlinarith [show width L = 4*(L/π)^2 from rfl]
  have v : (pairClock L).variance = (1-share L)*share L * π^2 := by
    simp [variance,mean,pairClock,Fin.sum_univ_two]
    ring
  rw [spread,v,p,div_pow,div_mul_cancel₀ _ (by positivity : π^2 ≠ 0),Real.sqrt_sq lo]

theorem pair_marginal : (pairClock L).source.average balanced =
    diagonal fun i => ((pairClock L).p i : ℂ) := by
  let B := pairClock L
  change B.source.average balanced = _
  ext i j
  rw [B.average_cell,endpoint_average]
  by_cases e : i = j
  · subst j
    rw [diagonal_apply_eq]
    have t : ((√(B.p i)):ℂ)^2 = B.p i := by exact_mod_cast Real.sq_sqrt (B.pos i)
    simp [← sq,t,show wave 0 = 1 by simp [wave],B]
  rw [diagonal_apply_ne _ e]
  have m : wave (B.energy i - B.energy j) = -1 := by
    apply antipodal
    fin_cases i <;> fin_cases j <;> simp_all [B,pairClock]
  simp [start,finish,m,show wave 0 = 1 by simp [wave]]

theorem pair_quiet : (pairClock L).quiet ((pairClock L).source.average balanced) := by
  intro i j ne
  rw [pair_marginal,diagonal_apply_ne _ (fun e => ne (congrArg _ e))]

theorem pair_score : (pairClock L).source.information balanced = ceiling L := by
  rw [Source.information,vNEntropy_eq_of_unitary_diag _ 1 (by simp) (by simp)
    (pairClock L).p (by simpa using pair_marginal L)]
  simp only [pure,integral_zero,sub_zero,Fin.sum_univ_two,pairClock,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  change -( (1-share L)*log (1-share L) + share L*log (share L)) = binEntropy (share L)
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [negMulLog_def]
  ring

theorem optimum (lo : 0 ≤ L) (hi : L ≤ π/2) :
    (pairClock L).quiet ((pairClock L).source.average balanced) ∧
    (pairClock L).source.budget L ∧
    (pairClock L).source.information balanced = ceiling L ∧
    ∀ (n : ℕ) [NeZero n] (B : Clock n) (ν : Measure Interval) [IsProbabilityMeasure ν],
      B.quiet (B.source.average ν) → B.source.budget L →
      B.source.information ν ≤ ceiling L :=
  ⟨pair_quiet L,((pairClock L).length_iff L).mpr (pair_spread L lo hi).le,pair_score L,
    fun _ _ B ν _ q b => (B.bound ν q b hi).1⟩

end
end PathClock.Clock
