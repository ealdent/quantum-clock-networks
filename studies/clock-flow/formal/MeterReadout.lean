import ClockFlow.MeterTheorem
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Recover reported branches by taking the selected partial
trace of the actual joined state. -/
noncomputable section
namespace ClockFlow.Meter
open Matrix Finset Flux
open scoped Kronecker ComplexConjugate
variable {I L O : Type*} [Fintype I] [Fintype L] [DecidableEq L]

def input (q : L → ℝ) (M : Obs I) : Obs (L × I) :=
  diagonal (fun l => (q l : ℂ)) ⊗ₖ M

def sliceAt (B : Obs (L × I)) (l : L) : Obs I :=
  Matrix.of fun i j => B (l,i) (l,j)

theorem first (q : L → ℝ) (M : Obs I) (U : Obs (L × I)) (x : L × I) (d : L) (j : I) :
    (U * input q M) x (d,j) = ∑ i, U x (d,i) * (q d * M i j) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single d]
  · simp [input,kroneckerMap_apply]
  · intro l _ n
    simp [input,kroneckerMap_apply,n]
  simp

theorem physical_slice {q : L → ℝ} (p : ∀ d, 0 ≤ q d) (M : Obs I)
    (U : Obs (L × I)) (l : L) :
    sliceAt (U * input q M * Uᴴ) l =
      ∑ d, tap q U (l,d) * M * (tap q U (l,d))ᴴ := by
  ext i j : 1
  rw [sliceAt,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]
  apply sum_congr rfl
  intro d _
  rw [Matrix.mul_apply]
  apply sum_congr rfl
  intro b _
  rw [first,conjTranspose_apply,Matrix.mul_apply,conjTranspose_apply,sum_mul,sum_mul]
  apply sum_congr rfl
  intro a _
  simp only [tap,of_apply,← starRingEnd_apply,map_mul,Complex.conj_ofReal]
  have e : ((Real.sqrt (q d)) : ℂ)^2 = q d := by exact_mod_cast Real.sq_sqrt (p d)
  linear_combination -(U (l,i) (d,a) * M a b * conj (U (l,j) (d,b))) * e

variable [DecidableEq O]

def record (tag : L → O) (s : O) (B : Obs (L × I)) : Obs I :=
  ∑ l, if tag l = s then sliceAt B l else 0

theorem readout {q : L → ℝ} (p : ∀ d, 0 ≤ q d) (M : Obs I)
    (U : Obs (L × I)) (tag : L → O) (s : O) :
    record tag s (U * input q M * Uᴴ) = act (reported q U tag s) M := by
  rw [reported,table_action,Fintype.sum_prod_type,record]
  apply sum_congr rfl
  intro l _
  by_cases n : tag l = s <;> simp [n,physical_slice p]

end ClockFlow.Meter
