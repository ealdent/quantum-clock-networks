import ClockFlow.GridSpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Near-perfect sampling: the loss in the sharp cost is within
an additive tail of a harmonic sum. -/
noncomputable section
namespace ClockFlow.Latch
open Real Finset Filter Topology

def harmonic (n : ℕ) : ℝ := ∑ i ∈ range n, (1:ℝ)/(i+1:ℝ)

theorem witness {δ : ℝ} {n : ℕ} (h : 0 ≤ δ) (b : 2*δ*n ≤ 1) (x : ℝ) :
    0 ≤ 1+2*δ*∑ i ∈ range n, sin (2*π*(i+1)*x) := by
  have r := sum_le_sum (s := range n)
    (fun i _ => neg_one_le_sin (2*π*((i:ℝ)+1)*x))
  simp at r
  nlinarith

theorem tail_one (m : ℝ) (hm : 0 < m) :
    1/(m+1)^2 ≤ 1/m-1/(m+1) := by
  field_simp
  nlinarith

theorem tail (n j : ℕ) (h : 0 < n) :
    ∑ i ∈ range j, 1/((n:ℝ)+i+1)^2 ≤ 1/(n:ℝ)-1/(n+j:ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,Nat.cast_succ,← add_assoc]
    linarith [tail_one ((n:ℝ)+j) (by positivity)]

variable {n : ℕ} {δ m : ℝ} {v : ℕ → ℝ}

theorem finite (h : 0 < n) (p : 0 ≤ δ)
    (near : ∀ i, v i ≤ δ/π * (1/(i+1:ℝ)))
    (far : ∀ i, v (n+i) ≤ δ/π * (2*n/π) * (1/((n:ℝ)+i+1)^2)) (j : ℕ) :
    (∑ i ∈ range (n+j), v i) ≤ δ/π * (harmonic n+2/π) := by
  rw [sum_range_add,mul_add]
  apply add_le_add
  · rw [harmonic,mul_sum]
    exact sum_le_sum fun i _ => near i
  have r := sum_le_sum (s := range j) (fun i _ => far i)
  rw [← mul_sum] at r
  apply le_trans r
  have t : (∑ i ∈ range j, 1/((n:ℝ)+i+1)^2) ≤ 1/(n:ℝ) :=
    (tail n j h).trans (sub_le_self _ (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left t (by positivity))
  exact le_of_eq (by field_simp)

theorem brackets (h : 0 < n) (p : 0 ≤ δ)
    (near : ∀ i, v i ≤ δ/π * (1/(i+1:ℝ)))
    (far : ∀ i, v (n+i) ≤ δ/π * (2*n/π) * (1/((n:ℝ)+i+1)^2))
    (converges : Tendsto (fun j => ∑ i ∈ range (n+j), v i) atTop (𝓝 m)) :
    m ≤ δ/π * (harmonic n+2/π) :=
  le_of_tendsto converges (Eventually.of_forall (finite h p near far))

end ClockFlow.Latch
