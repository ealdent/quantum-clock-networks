import Formal.ClockToleranceConvex

/-!
Collapse an arbitrary stochastic decision table to
three numbers. Preserve the uniform success probability
and do not increase the largest row cost.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (M : Choice d → Choice d → ℝ)
variable (z : ∀ p q, 0 ≤ M p q) (s : ∀ q, ∑ p, M p q = 1)
def hit := avg (fun p => M p p)
def near := avg (fun p => nearAvg p (M p))
def far := avg (fun p => farAvg p (M p))

include d2 s in
theorem normalized : hit M + 2*n d*near M + (n d)^2*far M = 1 := by
  rw [hit,near,far,← avg_mul,← avg_mul,← avg_add,← avg_add]
  simp only [total_row d2]
  unfold avg
  rw [sum_comm]
  simp only [s]
  exact avg_const d 1

def table : Scheme (n d) :=
  ⟨hit M,near M,far M,avg_nn _ (fun p => z p p),
    avg_nn _ (fun p => near_pos d2 p _ (z p)),
    avg_nn _ (fun p => far_pos p _ (z p)),
    normalized d2 M s⟩

theorem table_cost {q : ℝ} (v : ∀ p, spend p (M p) ≤ q) :
    (table d2 M z s).cost ≤ q := by
  change disk (hit M-near M) (near M-far M) ≤ q
  rw [hit,near,far,← avg_sub,← avg_sub]
  exact disk_avg _ _ q v

end ClockNetwork.Tolerance
