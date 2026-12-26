import Formal.ClockOverlapOdds

/-! A coherent pair of records. The two weights have a relative
phase of a quarter-turn. Even a general joint quantum test on one
pair cannot see this parameter if it is invariant under exchanging
both records. No clock is used as a phase reference. -/
noncomputable section
namespace ClockNetwork.Overlap.Pair
open Finset ComplexConjugate MatrixTest
variable {V : Type}

abbrev Double (V : Type) := V × V → ℂ
def superpose (u : Double V) (p : ℝ) : Double V := fun z =>
  Real.sqrt p * u z + (Complex.I * Real.sqrt (1-p)) * u z.swap

def entry (u : Double V) (z t : V × V) := conj (u z) * u t
def symmetricPart (u : Double V) (z t : V × V) :=
  entry u z t + entry u z.swap t.swap

theorem roots {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    (Real.sqrt p : ℂ)^2 + (Real.sqrt (1-p) : ℂ)^2 = 1 := by
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,Real.sq_sqrt lo,
    Real.sq_sqrt (sub_nonneg.mpr hi)]
  simp

theorem invisible (u : Double V) {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    symmetricPart (superpose u p) = symmetricPart u := by
  funext z t
  simp only [symmetricPart,entry,superpose,Prod.swap_swap,map_add,map_mul,Complex.conj_ofReal,
    Complex.conj_I]
  linear_combination (conj (u z) * u t + conj (u z.swap) * u t.swap) * roots lo hi -
    (conj (u z) * u t + conj (u z.swap) * u t.swap) * (Real.sqrt (1-p) : ℂ)^2 *
      Complex.I_sq

variable [Fintype V]

/-- Evaluating an arbitrary matrix effect, without assuming it is
diagonal, factorised, or even positive. -/
def mean (A : Op (V × V)) (u : Double V) :=
  ∑ z, ∑ t, A z t * entry u z t

def Anonymous (A : Op (V × V)) := ∀ z t, A z.swap t.swap = A z t

theorem average (A : Op (V × V)) (k : Anonymous A) (u : Double V) :
    (∑ z, ∑ t, A z t * symmetricPart u z t) = 2 * mean A u := by
  have e : (∑ z, ∑ t, A z t * entry u z.swap t.swap) = mean A u := by
    let s := Equiv.prodComm V V
    rw [mean,← Equiv.sum_comp s]
    refine sum_congr rfl fun z _ => ?_
    rw [← Equiv.sum_comp s]
    refine sum_congr rfl fun t _ => ?_
    change A z.swap t.swap * entry u z.swap.swap t.swap.swap = _
    rw [k z t,Prod.swap_swap,Prod.swap_swap]
  simp only [symmetricPart,mul_add,sum_add_distrib,e,two_mul,mean]

theorem all_tests (A : Op (V × V)) (k : Anonymous A) (u : Double V)
    {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    mean A (superpose u p) = mean A u := by
  have t := average A k (superpose u p)
  rw [invisible u lo hi,average A k] at t
  exact (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) t).symm

end ClockNetwork.Overlap.Pair
