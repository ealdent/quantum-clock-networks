import Frontiers.path_capacity.extensions.WindowSum
import Frontiers.path_capacity.extensions.GibbsWeights

/-! Short windows carry at most one bit if every occupied gap is a zero of the same date distribution. -/
namespace ClockStationary
open Real Finset
noncomputable section

variable {K I : Type} [Fintype K] [Fintype I]
  {A : Dates K} {x : I → ℝ} {p : I → ℝ}

/-- Entropy in nats. The frequencies may all be translated together. -/
theorem entropy (h : zeros A x) (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) :
    (∑ i, negMulLog (p i)) ≤ log 2 - 1/2 + 2 * ∑ i, p i * (x i)^2 ∧
    ((∑ i, negMulLog (p i)) = log 2 - 1/2 + 2 * ∑ i, p i * (x i)^2 →
      Fintype.card I = 2) := by
  let q i := G (x i) / peak
  have pos : 0 < peak := by unfold peak;positivity
  have e : (∑ i, q i) = (∑ i, G (x i)) / peak := by
    simp only [q,div_eq_mul_inv,← Finset.sum_mul]
  have s := gaussian A x h
  have k := gibbs hp sp (fun i => div_pos (positive (x i)) pos)
    (by rw [e,div_le_one pos]; exact s.1 : (∑ i, q i) ≤ 1)
  have m (i) : p i * (-log (q i)) = p i * (log 2 - 1/2) + 2 * (p i * (x i)^2) := by
    rw [show q i = G (x i) / peak from rfl,log_div (positive _).ne' pos.ne',G,peak,
      log_mul (by norm_num : (2:ℝ) ≠ 0) (exp_pos _).ne',log_exp,log_exp]
    ring
  have b : (∑ i, p i * (-log (q i))) = log 2 - 1/2 + 2 * ∑ i, p i * (x i)^2 := by
    simp only [m,sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,sp,one_mul]
  refine ⟨k.1.trans_eq b,fun t => s.2 ?_⟩
  exact (div_eq_one_iff_eq pos.ne').mp (e.symm.trans (k.2 (t.trans b.symm)).1)

theorem one_bit (h : zeros A x) (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (l : (∑ i, p i * (x i)^2) ≤ 1/4) :
    (∑ i, negMulLog (p i)) ≤ log 2 ∧
    ((∑ i, negMulLog (p i)) = log 2 → (∑ i, p i * (x i)^2) = 1/4 ∧
      Fintype.card I = 2 ∧ ∀ i, p i = 1/2) := by
  obtain ⟨u,v⟩ := entropy h hp sp
  refine ⟨by linarith,fun t => ?_⟩
  have c := v (by linarith)
  exact ⟨by linarith,c,binary hp sp c t.ge⟩

end
end ClockStationary
