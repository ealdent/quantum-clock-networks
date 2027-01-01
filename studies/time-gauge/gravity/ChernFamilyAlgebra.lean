import ChernBase

/-! # A rotating block for the Chern–Simons label

Compute the Christoffel symbols and the Chern–Simons density first in
a differential algebra. No coordinate integral occurs in this calculation.
-/
noncomputable section
namespace ADM.Quantum.Chern.Family
open TorusSpace Wheeler ADM.Chern
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1500000

variable {S : Type} [CommRing S]

def block (a x y : S) : Tensor S :=
  ![![1,0,0], ![0,a+x,y], ![0,y,a-x]]

theorem block_sym (a x y : S) : Sym (block a x y) := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem block_det (a x y : S) : det (block a x y) = a^2 - (x^2+y^2) := by
  simp [det, block]
  ring

theorem inverse_block {a x y : S} (h : a^2 - (x^2+y^2) = 1) :
    act (block a (-x) (-y)) (block a x y) = delta := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [act, block, delta, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination h

/-- The lower two rows encode the two transverse components of the
connection. Its lower indices are symmetric. -/
def coeff (s t p q r : S) : Connection S :=
  ![![![0,0,0], ![0,s,-t], ![0,-t,-s]],
    ![![0,-p,q-r], ![-p,0,0], ![q-r,0,0]],
    ![![0,q+r,p], ![q+r,0,0], ![p,0,0]]]

variable [Algebra ℝ S] (C : Chart S)

/-- The cubic trace cancels, as do the derivatives of the antisymmetric
part in the transverse block. -/
theorem coeff_density (s t p q r : S) :
    density C (coeff s t p q r) = 2 * (t * C.d 0 p - s * C.d 0 q +
      q * C.d 0 s - p * C.d 0 t) := by
  simp [density, cyc, tr, diag, coeff, slice, dT, act, Fin.sum_univ_three]
  ring

theorem levi_block (a x y e : S) (da : ∀ i, C.d i a = 0)
    (dx : ∀ i, C.d i x = if i = 0 then -e*y else 0)
    (dy : ∀ i, C.d i y = if i = 0 then e*x else 0) :
    levi C (block a x y) (block a (-x) (-y)) =
      coeff (half S*e*y) (half S*e*x) (a*(half S*e*y)) (a*(half S*e*x))
        (half S*e*(x^2+y^2)) := by
  funext l i j
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [levi, firstKind, block, coeff, Fin.sum_univ_three, da, dx, dy] <;> ring

theorem density_block (a x y e : S) (he : e^2 = 1)
    (da : ∀ i, C.d i a = 0) (de : ∀ i, C.d i e = 0)
    (dx : ∀ i, C.d i x = if i = 0 then -e*y else 0)
    (dy : ∀ i, C.d i y = if i = 0 then e*x else 0) :
    density C (levi C (block a x y) (block a (-x) (-y))) = e*a*(x^2+y^2) := by
  rw [levi_block C a x y e da dx dy, coeff_density]
  simp only [Derivation.leibniz, smul_eq_mul, da, de, d_half, dx, dy, if_true,
    mul_zero, add_zero]
  calc
    _ = (2*half S)^2 * e^2 * (e*a*(x^2+y^2)) := by ring
    _ = _ := by rw [two_half, he, one_pow, one_mul, one_mul]

#print axioms inverse_block
#print axioms coeff_density
#print axioms levi_block
#print axioms density_block
end ADM.Quantum.Chern.Family
