import Frontiers.path_capacity.extensions.BinaryTangent
import Frontiers.path_capacity.extensions.TimeEntropy

/-! The sharp upper envelope up to and including one bit. -/
namespace ClockStationary
open Real Finset
noncomputable section

open PathQubit
variable {K I : Type} [Fintype K] [Fintype I]
  {A : Dates K} {x : I → ℝ} {p : I → ℝ} {s : ℝ}

theorem interior (h : zeros A x) (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (v : 4 * ∑ i, p i * (x i)^2 = s) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    (∑ i, negMulLog (p i)) ≤ ent s ∧
    ((∑ i, negMulLog (p i)) = ent s → Fintype.card I = 2) := by
  obtain ⟨a,b,m,d,r⟩ := compression h (coefficient hs)
  let k := temp s
  let z := kernel k a + kernel k b
  let q i := kernel k (x i) / z
  have u : 0 < z := add_pos (exp_pos _) (exp_pos _)
  have l : (∑ i, q i) = (∑ i, kernel k (x i))/z := by
    simp only [q,div_eq_mul_inv,← Finset.sum_mul]
  have g := gibbs hp sp (fun i => (show 0 < q i from div_pos (exp_pos _) u))
    (by rw [l,div_le_one u];exact d)
  have w (i) : p i * (-log (q i)) = p i * log z + k * (p i * (x i)^2) := by
    rw [show q i = exp (-k * (x i)^2) / z from rfl,log_div (exp_pos _).ne' u.ne',log_exp]
    ring
  have e : (∑ i, p i * (-log (q i))) ≤ ent s := by
    simp only [w,sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,sp,one_mul]
    have j : log z ≤ ent s - k*s/4 := binary_envelope hs m
    linarith only [j,congrArg (fun y : ℝ => k*y) v]
  refine ⟨g.1.trans e,fun t => r ?_⟩
  exact (div_eq_one_iff_eq u.ne').mp
    (l.symm.trans (g.2 (g.1.antisymm (e.trans_eq t.symm))).1)

theorem frozen (h : zeros A x) (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (v : ∑ i, p i * (x i)^2 = 0) : (∑ i, negMulLog (p i)) = 0 := by
  classical
  have a (i) : x i = 0 := by
    have m := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hp j).le (sq_nonneg _))).mp v i (mem_univ _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp m).resolve_left (hp i).ne')
  have k (i) : p i = 1 := by
    rw [← sp]
    exact (sum_eq_single_of_mem i (mem_univ _) fun j _ ne =>
      ((h j i ne).1 ((a j).trans (a i).symm)).elim).symm
  simp [k]

theorem sharp (h : zeros A x) (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (v : 4 * ∑ i, p i * (x i)^2 = s) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (∑ i, negMulLog (p i)) ≤ ent s ∧
    (0 < s → (∑ i, negMulLog (p i)) = ent s → Fintype.card I = 2) := by
  rcases hs.1.eq_or_lt with a|a
  · rw [frozen h hp sp (by linarith),← a,ent_zero]
    exact ⟨le_rfl,fun e => (lt_irrefl _ e).elim⟩
  rcases hs.2.eq_or_lt with b|b
  · have m := one_bit h hp sp (by linarith)
    rw [b,show ent 1 = log 2 by simp [ent,rad,binEntropy_two_inv]]
    exact ⟨m.1,fun _ r => (m.2 r).2.1⟩
  have k := interior h hp sp v ⟨a,b⟩
  exact ⟨k.1,fun _ => k.2⟩

end
end ClockStationary
