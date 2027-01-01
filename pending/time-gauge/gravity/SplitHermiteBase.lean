import SplitLimitBase

/-! # Monic Hermite polynomials at a complex argument -/
noncomputable section
namespace ADM.Split.Hermite
open Finset
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

/-- Probabilists' Hermite recurrence scaled to variance V. -/
def P (z : ℂ) (V : ℝ) : ℕ → ℂ
  | 0 => 1
  | 1 => z
  | k+2 => z * P z V (k+1) - ((k:ℂ)+1) * V * P z V k

def weight (V : ℝ) (k : ℕ) : ℝ := (k.factorial : ℝ) * V^k

theorem weight_pos {V : ℝ} (hV : 0 < V) (k : ℕ) : 0 < weight V k := by
  have hf := Nat.factorial_pos k
  unfold weight
  positivity

theorem weight_succ (V : ℝ) (k : ℕ) :
    weight V (k+1) = ((k:ℝ)+1) * V * weight V k := by
  simp only [weight,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

#print axioms P
#print axioms weight_pos
#print axioms weight_succ
end ADM.Split.Hermite
