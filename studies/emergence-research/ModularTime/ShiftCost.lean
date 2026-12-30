import ModularTime.PathMode
import Mathlib.Algebra.BigOperators.Field

/-! Independent fair addition on {0,...,n-1}. The marginal is specified
by equality for every real test function on the output alphabet. -/
namespace ModularTime.Coordination.Path
open Real Finset
noncomputable section

def entropy (m : ℕ) (p : ℕ → ℝ) := -∑ i ∈ range m, en (p i)

structure Shift (n : ℕ) (p q : ℕ → ℝ) : Prop where
  nonnegative : ∀ i ∈ range n, 0 ≤ p i
  unit : ∑ i ∈ range n, p i = 1
  marginal : ∀ f : ℕ → ℝ, ∑ i ∈ range n, p i * (f i+f (i+1)) =
    2*∑ i ∈ range (n+1), q i*f i

variable {n : ℕ} {p q : ℕ → ℝ} (w : Shift n p q)
include w

theorem total : ∑ i ∈ range (n+1), q i = 1 := by
  have a := w.marginal (fun _ => 1)
  simp only [mul_one,← sum_mul, w.unit] at a
  linarith

theorem component {k : ℕ} (hk : k ∈ range (n+1)) :
    ∑ i ∈ range n, p i * ((if i=k then (1:ℝ) else 0)+(if i+1=k then 1 else 0)) = 2*q k := by
  have h := w.marginal (fun j => if j=k then 1 else 0)
  simpa [mul_ite,hk] using h

private theorem comp_nonneg (k : ℕ) (i : ℕ) (hi : i ∈ range n) :
    0 ≤ p i * ((if i=k then (1:ℝ) else 0)+(if i+1=k then 1 else 0)) := by
  apply mul_nonneg (w.nonnegative i hi)
  split_ifs <;> norm_num

theorem qpos {k : ℕ} (hk : k ∈ range (n+1)) : 0 ≤ q k := by
  have a := sum_nonneg (comp_nonneg w k)
  rw [component w hk] at a
  linarith

theorem support {i : ℕ} (hi : i ∈ range n) (hp : 0 < p i) : 0 < q i ∧ 0 < q (i+1) := by
  obtain ⟨s,t⟩ := edge_members hi
  have a := single_le_sum (comp_nonneg w i) hi
  have b := single_le_sum (comp_nonneg w (i+1)) hi
  rw [component w s] at a
  rw [component w t] at b
  simp at a b
  constructor <;> linarith

def gain (n : ℕ) (q : ℕ → ℝ) (i : ℕ) := √(q i)*√(q (i+1))/root n

theorem sum_gain (hn : 0 < n) : ∑ i ∈ range n, gain n q i ≤ 1 := by
  have a := path_ceiling n (fun i => √(q i))
  rw [sum_congr rfl (show ∀ i ∈ range (n+1), (√(q i))^2 = q i from
    fun _ h => sq_sqrt (qpos w h)), total w, mul_one] at a
  unfold gain
  rwa [← Finset.sum_div,div_le_one (root_pos hn)]

theorem difference (hn : 0 < n) :
    entropy (n+1) q - entropy n p + log (root n) =
    ∑ i ∈ range n, rel (p i) (gain n q i) := by
  have a : ∀ i ∈ range n, rel (p i) (gain n q i) =
      en (p i) + p i*log (root n) - p i*(log (q i)+log (q (i+1)))/2 := by
    intro i hi
    unfold rel gain
    rcases (w.nonnegative i hi).eq_or_lt with e|h
    · simp [← e]
    obtain ⟨s,t⟩ := support w hi h
    rw [log_div (by positivity) (root_pos hn).ne',log_mul (by positivity) (by positivity),
      log_sqrt s.le,log_sqrt t.le]
    ring
  have e := w.marginal (fun i => log (q i))
  unfold entropy
  rw [sum_congr rfl a,sum_sub_distrib,sum_add_distrib,← sum_mul,w.unit,← Finset.sum_div,e]
  unfold en
  ring

theorem lower (hn : 0 < n) : -log (root n) ≤ entropy (n+1) q - entropy n p := by
  have h : ∀ i ∈ range n, p i-gain n q i ≤ rel (p i) (gain n q i) := by
    intro i hi
    rcases (w.nonnegative i hi).eq_or_lt with e|b
    · have a : 0 ≤ gain n q i := div_nonneg (by positivity) (root_pos hn).le
      rw [← e]
      simp [rel,en,a]
    obtain ⟨u,t⟩ := support w hi b
    have a : 0 < gain n q i := div_pos (by positivity) (root_pos hn)
    have c := scalar b.le (log (gain n q i))
    rw [exp_log a] at c
    unfold rel
    linarith
  have z := sum_le_sum h
  rw [sum_sub_distrib,w.unit,← difference w hn] at z
  linarith [sum_gain w hn]

end
end ModularTime.Coordination.Path
