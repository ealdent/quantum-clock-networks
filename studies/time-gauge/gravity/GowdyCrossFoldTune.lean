import GowdyCrossFoldRates

/-! # Prescribe both Noether charges, the scale momentum and the clock acceleration -/
noncomputable section
namespace ADM.Gowdy.Cross.Fold
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Real Set Cauchy Noether
open Canonical (secondOriginal slice_trace develop)
variable {A B C m : ℝ} {φ ψ γ : Field}

/-- A prescribed dilation charge n and shift charge j leave the mean acceleration
free when n is nonzero. Every negative acceleration works also at n = 0. -/
theorem tune (n j a : ℝ) (ha : n ≠ 0 ∨ a < 0) :
    ∃ A B C : ℝ, 0 < A ∧ -(π*A*B) = n ∧ 2*π*C = j ∧
      (B^2 - A^2 + 2*C^2)/2 = a := by
  let C := j/(2*π)
  let x := C^2 - a
  let y := -n/π
  let z := √(x^2+y^2)
  have hz : 0 ≤ z := sqrt_nonneg _
  have hz2 : z^2 = x^2+y^2 := sq_sqrt (by positivity)
  have hp : 0 < x+z := by
    rcases ha with h|h
    · have hy : y ≠ 0 := div_ne_zero (neg_ne_zero.mpr h) pi_pos.ne'
      by_contra! he
      nlinarith [sq_pos_of_ne_zero hy,mul_nonneg (show 0 ≤ -x-z by linarith)
        (show 0 ≤ -x+z by linarith)]
    · unfold x
      nlinarith [sq_nonneg C]
  let A := √(x+z)
  have hA : 0 < A := sqrt_pos.mpr hp
  have hA2 : A^2 = x+z := sq_sqrt hp.le
  let B := y/A
  have hAB : A*B = y := mul_div_cancel₀ _ hA.ne'
  have hB : B^2 = z-x := by
    apply mul_left_cancel₀ (sq_pos_of_pos hA).ne'
    rw [← mul_pow,hAB,hA2]
    nlinarith
  refine ⟨A,B,C,hA,?_,mul_div_cancel₀ _ (by positivity),?_⟩
  · rw [mul_assoc,hAB]
    unfold y
    field_simp
  · rw [hA2,hB]
    unfold x
    ring

theorem prescribe (n j a m : ℝ) (ha : n ≠ 0 ∨ a < 0) :
    ∃ A B C φ ψ γ, Solution A B C m φ ψ γ ∧
      Riem φ ψ γ 0 1 2 3 (1,0) ≠ 0 ∧ ¬ DiagonalOn φ ψ (𝓝 (1,0)) ∧
      (∀ t : ℝ, 0 < t → N φ ψ t = n ∧ J φ ψ t = j) ∧
      logMean φ 0 = 0 ∧ deriv (logMean φ) 0 = 0 ∧ deriv (deriv (logMean φ)) 0 = a := by
  obtain ⟨A,B,C,hA,hN,hJ,ha⟩ := tune n j a ha
  obtain ⟨φ,ψ,γ,h⟩ := exists_solution A B C m
  obtain ⟨hr,hd⟩ := mixed h hA.ne'
  refine ⟨A,B,C,φ,ψ,γ,h,hr,hd,?_,?_,stationary h,(acceleration h).trans ha⟩
  · intro t ht
    exact ⟨(charges h t ht).1.trans hN,(charges h t ht).2.trans hJ⟩
  · simp [logMean,circle,fun x => (trace h x).1]

#print axioms tune
#print axioms prescribe

end ADM.Gowdy.Cross.Fold
