import Formal.ClockOverlapMeasurement

/-! Real quadratic forms of complex matrices. A binary effect is
assumed to have an acceptance weight between zero and total mass
on every input. No condition on time or seed distribution. -/
noncomputable section
namespace ClockNetwork.Overlap.Stack
open Wire Resident RingPair
open Resident.Ring (Mask turn Good bad ahead back)
variable {n m : ℕ}

open MatrixTest Finset ComplexConjugate
variable {V : Type} [Fintype V]

def form (A : Op V) (x y : V → ℂ) :=
  ∑ i, ∑ j, conj (x i) * A i j * y j

def value (A : Op V) (x : V → ℂ) := (form A x x).re
def effect (A : Op V) := ∀ x, 0 ≤ value A x ∧ value A x ≤ Law.mass x

def add (a b : ℝ) (x y : V → ℂ) := fun i => (a : ℂ) * x i + b * y i

theorem left (A : Op V) (x y z : V → ℂ) (a b : ℝ) :
    form A (add a b x y) z = a * form A x z + b * form A y z := by
  simp only [form,add,map_add,map_mul,Complex.conj_ofReal,add_mul,mul_assoc,
    mul_sum,sum_add_distrib]

theorem right (A : Op V) (x y z : V → ℂ) (a b : ℝ) :
    form A z (add a b x y) = a * form A z x + b * form A z y := by
  simp only [form,add,mul_add,mul_sum,sum_add_distrib]
  congr 1
  all_goals
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

theorem expansion (A : Op V) (x y : V → ℂ) (a b : ℝ) :
    value A (add a b x y) = a^2 * value A x + b^2 * value A y +
      a*b * ((form A x y).re + (form A y x).re) := by
  simp only [value,left,right,Complex.add_re,Complex.re_ofReal_mul]
  ring

def identityMatrix (V : Type) : Op V := fun i j => by
  classical
  exact if i = j then 1 else 0

theorem identityForm (x y : V → ℂ) : form (identityMatrix V) x y = Law.inner x y := by
  classical
  simp [form,identityMatrix,Law.inner,ite_mul,mul_ite]

theorem norm (x : V → ℂ) : value (identityMatrix V) x = Law.mass x := by
  rw [value,identityForm,Law.norm,Complex.ofReal_re]

theorem real_symm (x y : V → ℂ) : (Law.inner x y).re = (Law.inner y x).re := by
  simp only [Law.inner,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem mass_add (x y : V → ℂ) (a b : ℝ) :
    Law.mass (add a b x y) = a^2 * Law.mass x + b^2 * Law.mass y +
      2*a*b * (Law.inner x y).re := by
  rw [← norm,expansion,norm,norm,identityForm,identityForm,real_symm y x]
  ring

end ClockNetwork.Overlap.Stack
