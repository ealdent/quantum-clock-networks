import Formal.ClockLampDecisionLamp

/-!
For each reported time group add the signed bright-light
differences before taking the absolute value. This gives the
exact optimum and can never increase information.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDecision
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial
variable {A B : Type} [Fintype A] [Fintype B]

def merge (g : A → B) (x : A → ℝ) (b : B) := ∑ i ∈ univ with g i = b, x i

def pool (g : A → B) (p : Results A) (b : B) (j : ZMod 2) :=
  merge g (fun i => p i j) b

omit [Fintype B] in
theorem pooled (g : A → B) {r : A → ℝ} {p : Results A}
    (h : ∀ i, ∑ j, p i j = r i) (b : B) :
    ∑ j, pool g p b j = merge g r b := by
  unfold pool merge
  rw [sum_comm]
  exact sum_congr rfl fun i _ => h i

theorem grouped (g : A → B) {p n : Results A} {r : A → ℝ} (t : ∑ i, r i = 1)
    (h : ∀ i, ∑ j, p i j = r i) (k : ∀ i, ∑ j, n i j = r i) :
    IsGreatest {s | ∃ d, admissible d ∧ score (joint (pool g p)) (joint (pool g n)) d = s}
      (value (merge g (diff p n))) := by
  have u : ∑ i, merge g r i = 1 := (sum_fiberwise _ g _).trans t
  have b : merge g (diff p n) = diff (pool g p) (pool g n) := by
    funext i
    simp only [diff,pool,merge,sum_sub_distrib]
  rw [b]
  exact lamp u (pooled g h) (pooled g k)

theorem loses (g : A → B) (δ : A → ℝ) : value (merge g δ) ≤ value δ := by
  have e (j : B) : |merge g δ j| ≤ merge g (fun i => |δ i|) j :=
    Finset.abs_sum_le_sum_abs _ _
  have f := sum_le_sum (s:=univ) fun i _ => e i
  have l := f.trans_eq (sum_fiberwise univ g (fun i => |δ i|))
  unfold value
  exact add_le_add le_rfl (div_le_div_of_nonneg_right l (by norm_num))

end ClockNetwork.LampDecision
