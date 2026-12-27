import Formal.ClockSparseCycleTransfer

/-!
Two nonzero entries bound the total input weight. A vanishing pair or triple gives the corresponding lower bound on the output weight.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SparseCycle
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
variable {J : Type} [Fintype J] {p q : J} {x y : J → ℂ} {S : ℝ}

structure Sparse (x : J → ℂ) (p q : J) (S : ℝ) : Prop where
  distinct : p ≠ q
  cancel : x q = -x p
  bound : Complex.normSq (x p) ≤ 4*S^2
  support : ∀ k, k ≠ p → k ≠ q → x k = 0

theorem Sparse.mass (h : Sparse x p q S) : weight x ≤ 8*S^2 := by
  unfold weight
  rw [← sum_subset (subset_univ ({p,q} : Finset J)) (by
      intro k _ e
      simp only [mem_insert,mem_singleton,not_or] at e
      rw [h.support _ e.1 e.2,Complex.normSq_zero]),
      sum_pair h.distinct,h.cancel,Complex.normSq_neg]
  linarith [h.bound]

theorem partialMass (y : J → ℂ) (s : Finset J) :
    ∑ k ∈ s, (y k).re^2 ≤ weight y := by
  apply le_trans (b:=∑ k ∈ s, Complex.normSq (y k))
  · exact sum_le_sum fun k _ => by
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg (y k).im]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun i _ _ => Complex.normSq_nonneg _)

theorem pair (g : p ≠ q) (h : y p + y q = 0) :
    2 * (y p).re^2 ≤ weight y := by
  have b := partialMass y {p,q}
  rw [sum_pair g] at b
  have e := congrArg Complex.re h
  rw [Complex.add_re,Complex.zero_re] at e
  calc
    _ = (y p).re^2 + (y q).re^2 := by rw [show (y q).re = -(y p).re by linarith]; ring
    _ ≤ _ := b

theorem triple {k : J} (g : p ≠ q) (a : p ≠ k) (b : q ≠ k) (h : y p + y q + y k = 0) :
    3 * (y p).re^2 ≤ 2 * weight y := by
  have d := partialMass y {p,q,k}
  rw [sum_insert (by simp [g,a]),sum_pair b] at d
  have e := congrArg Complex.re h
  rw [Complex.add_re,Complex.add_re,Complex.zero_re] at e
  rw [show (y p).re = -(y q).re - (y k).re by linarith] at d ⊢
  nlinarith [sq_nonneg ((y q).re-(y k).re)]

end ClockNetwork.SparseCycle
