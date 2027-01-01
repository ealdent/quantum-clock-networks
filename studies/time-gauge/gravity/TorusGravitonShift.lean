import TorusGravitonShiftTail

/-! # Finite pair marginals imply a sharp approximate eigenvector estimate -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral vacuum Space)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 650000
variable {i j : Site} {N M n m : ℕ} {x : ↥neutral} {z : ℂ} {ε : ℝ}

/-- Only N diagonal and N adjacent entries are needed. -/
theorem down_estimate (hx : ‖x‖ = 1)
    (hr : ∀ n : ℕ, n < N →
      ‖unitEntry i x.val (n+1) (n+1) - geometric z (n+1) (n+1)‖ ≤ ε ∧
      ‖unitEntry i x.val n (n+1) - geometric z n (n+1)‖ ≤ ε) :
    |‖down i N x - z • x‖^2 - ‖z‖^(2*N+2)| ≤ (N:ℝ) * ((1+2*‖z‖)*ε) := by
  rw [down_cost i N z hx,← geometric_tail]
  exact shiftCost_error z hr

theorem down_exact (hx : ‖x‖ = 1)
    (hr : ∀ n m : ℕ, n ≤ N → m ≤ N →
      unitEntry i x.val n m = ((1-‖z‖^2 : ℝ):ℂ) * conj z^n * z^m) :
    ‖down i N x - z • x‖^2 = ‖z‖^(2*N+2) := by
  have h := down_estimate (i:=i) (N:=N) (z:=z) (ε:=0) hx (by
    intro n hn
    rw [hr (n+1) (n+1) hn hn,hr n (n+1) hn.le hn]
    simp [geometric])
  simpa [abs_nonpos_iff,sub_eq_zero] using h

theorem down_residual (hx : ‖x‖ = 1) (hz : ‖z‖ ≤ 1)
    (hr : ∀ n m : ℕ, n ≤ N → m ≤ N →
      ‖unitEntry i x.val n m - ((1-‖z‖^2 : ℝ):ℂ) * conj z^n * z^m‖ ≤ ε) :
    ‖down i N x - z • x‖^2 ≤ ‖z‖^(2*N+2) + 3*N*ε := by
  have hε := (norm_nonneg _).trans (hr 0 0 (Nat.zero_le N) (Nat.zero_le N))
  have h := down_estimate (i:=i) (N:=N) (z:=z) (ε:=ε) hx
    (fun n hn => ⟨hr _ _ hn hn,hr _ _ hn.le hn⟩)
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show 1+2*‖z‖ ≤ 3 by linarith) hε) (Nat.cast_nonneg (α:=ℝ) N)
  linarith only [hb,(abs_le.mp h).2]

#print axioms down_norm
#print axioms down_commute
#print axioms down_estimate
#print axioms down_exact
#print axioms down_residual

end ADM.Quantum.Osgood.Pair
