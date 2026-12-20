import Formal.ClockCircuitReadRank

/-!
An auxiliary determinant. All entries in a row start
at a common value. Change the diagonal in every row but
one, keeping that one row constant and nonzero. This
breaks every possible linear dependence of the columns.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CircuitRead
open Readout Resonance Register Offset Apparatus Grouped

open Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

theorem centered (A : Matrix I I ℂ) (v c : I → ℂ)
    (a : ∀ i j, j ≠ i → A i j = v i)
    (z : A.mulVec c = 0) (i : I) :
    (A i i - v i) * c i = -(v i * ∑ j, c j) := by
  have h : ∑ j, (A i j - v i) * c j = (A i i - v i) * c i :=
    sum_eq_single_of_mem i (mem_univ _) fun j _ e => by rw [a i j e,sub_self,zero_mul]
  have p : ∑ j, A i j * c j = 0 := congrFun z i
  simp only [sub_mul,sum_sub_distrib,p,zero_sub,← mul_sum] at h
  simpa only [sub_mul] using h.symm

theorem broken [DecidableEq I] (A : Matrix I I ℂ) (v : I → ℂ) (k : I)
    (a : ∀ i j, j ≠ i → A i j = v i)
    (b : A k k = v k) (p : v k ≠ 0)
    (e : ∀ i, i ≠ k → A i i ≠ v i) : A.det ≠ 0 := by
  intro h
  obtain ⟨c,m,z⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have r := centered A v c a z k
  rw [b,sub_self,zero_mul,eq_neg_iff_add_eq_zero,zero_add] at r
  have t := (mul_eq_zero.mp r).resolve_left p
  have q (i : I) (n : i ≠ k) : c i = 0 := by
    have l := centered A v c a z i
    rw [t,mul_zero,neg_zero] at l
    exact (mul_eq_zero.mp l).resolve_left (sub_ne_zero.mpr (e i n))
  apply m
  funext i
  by_cases y : i = k
  · rw [sum_eq_single_of_mem k (mem_univ _) (fun j _ d => q j d)] at t
    exact y.symm ▸ t
  exact q i y

end ClockNetwork.CircuitRead
