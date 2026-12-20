import Formal.ClockFiniteDialLabels

/-!
Give each label an unnormalized marker direction. Its coordinates all
have modulus one. The weighted sum of outer products is the identity.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

variable {I A : Type} [Fintype A] {E : I → ℝ} {a : ℝ}

open scoped ComplexConjugate
open Selection
namespace Rule
variable (R : Rule E a A) (b : ℝ)

def vector (k : A) (i : I) := rotation (b+a*E i) (R.time k)

theorem correlation (k : A) (i j : I) :
    R.vector b k i * conj (R.vector b k j) = rotation (a*(E i-E j)) (R.time k) := by
  rw [vector,vector,flip_time,rotation,rotation,rotation,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem orthogonal (i j : I) :
    ∑ k, (R.prob k:ℂ) * (R.vector b k i * conj (R.vector b k j)) =
      if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j
    simp only [vector,rotation_unit,mul_one,← Complex.ofReal_sum,R.total,Complex.ofReal_one,
      if_true]
  simp only [R.correlation,if_neg h,R.zero i j h]

variable [Fintype I]

def read (k : A) := (R.prob k:ℂ) • outer (R.vector b k)

theorem coordinate (u : I → ℂ) (i : I) :
    ∑ k, read R b k u i = u i := by
  have h (k : A) :
      read R b k u i = ∑ j, (R.prob k:ℂ) * (R.vector b k i * conj (R.vector b k j)) * u j := by
    simp only [read,LinearMap.smul_apply,outer_apply,dot,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp only [h]
  rw [sum_comm]
  simp only [← sum_mul,orthogonal]
  simp

theorem complete : ∑ k, R.read b k = 1 := by
  apply LinearMap.ext
  intro u
  funext i
  rw [LinearMap.sum_apply,sum_apply,R.coordinate,Module.End.one_apply]

end Rule

end ClockNetwork.FiniteDial
