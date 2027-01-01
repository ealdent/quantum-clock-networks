import LapseBudgetCube

/-! # Summing the inequality on finite frequency cubes -/
noncomputable section
namespace ADM.LapseShell.Budget
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {k : Mode} {i : Axis} {r u v p q x y A C b : ℝ}

theorem apportion (n : ℕ) {f : Mode → ℝ} (hf : ∀ k, 0 ≤ f k) :
    (∑ k ∈ cube n, f k) ≤ f 0 + ∑ k ∈ cube n, ∑ i, share (next k i) i * f (next k i) := by
  have he : (∑ k ∈ cube n, f k) =
      ∑ k ∈ cube n, ((if k = 0 then f k else 0) + ∑ i, share k i * f k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = 0
    · simp [hk,share]
    rw [if_neg hk,zero_add,← Finset.sum_mul,share_sum hk,one_mul]
  have hz : (0:Mode) ∈ cube n := mem.mpr fun _ => Nat.zero_le _
  rw [he,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos hz,Finset.sum_comm,
    Finset.sum_comm (s:=cube n)]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => incoming n i hf)

theorem control (n : ℕ) {U : Mode → ℝ} {e : Mode → Axis → ℝ}
    (hU : ∀ k, 0 ≤ U k)
    (he : ∀ k i, share (next k i) i * sink (next k i) (U (next k i)) ≤
      route k i * source k (U k) + e k i) :
    14 * (∑ k ∈ cube n, weight (height k)*U k) ≤
      sink 0 (U 0) + ∑ k ∈ cube n, ∑ i, e k i := by
  have hp : ∀ k, 0 ≤ sink k (U k) :=
    fun k => mul_nonneg (mul_nonneg (by positivity) (weight_pos (height_pos k)).le) (hU k)
  have hl := apportion n hp
  have hd := Finset.sum_le_sum (s:=cube n) fun k _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun i _ => he k i
  have hs := Finset.sum_le_sum (s:=cube n) fun k _ => absorb k (hU k)
  simp only [Finset.sum_add_distrib] at hd hs
  rw [Finset.mul_sum]
  simp only [← mul_assoc]
  linarith only [hl,hd,hs]
#print axioms apportion
#print axioms control

end ADM.LapseShell.Budget
