import SplitIIDBase
import SplitHermiteBase

/-! # Gaussian mixed moments of powers and monic Hermite polynomials -/
noncomputable section
namespace ADM.Split.Escape
open SplitLimit TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def G (V : ℝ) : ℕ → ℕ → ℂ
  | 0, m => IID.gaussian (V:ℂ) m
  | _+1, 0 => 0
  | k+1, m+1 => ((m:ℂ)+1) * V * G V k m

theorem G_inc (V : ℝ) (k m : ℕ) :
    G V (k+1) (m+1) = ((m:ℂ)+1) * V * G V k m := rfl

theorem G_one (V : ℝ) (m : ℕ) : G V 1 m = G V 0 (m+1) := by
  cases m <;> simp [G, IID.gaussian]

theorem G_step (V : ℝ) (k m : ℕ) :
    G V (k+2) m = G V (k+1) (m+1) - ((k:ℂ)+1) * V * G V k m := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero => simp [G,IID.gaussian]
    | succ m =>
      rw [G_inc V 1 m, G_one V m, G_inc V 0 (m+1)]
      push_cast
      ring
  | succ k h =>
    cases m with
    | zero => simp [G]
    | succ m =>
      rw [G_inc V (k+2) m, h m, G_inc V (k+1) (m+1), G_inc V k m]
      push_cast
      ring

theorem G_zero (V : ℝ) {k m : ℕ} (h : m < k) : G V k m = 0 := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [G,ih (by omega),mul_zero]

theorem G_diag (V : ℝ) (k : ℕ) : G V k k = (Hermite.weight V k:ℂ) := by
  induction k with
  | zero => simp [G, IID.gaussian,Hermite.weight]
  | succ k ih =>
    rw [G,ih,Hermite.weight_succ]
    push_cast
    rfl

#print axioms G_inc
#print axioms G_one
#print axioms G_step
#print axioms G_zero
#print axioms G_diag

end ADM.Split.Escape
