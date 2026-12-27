import Formal.ClockArithmeticMatrix

/-!
A left matrix giving the transpose Vandermonde after reduction
certifies full rank before reduction. No floating-point determinant.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {S R : Type} [CommRing S] [CommRing R] [IsDomain S] [IsDomain R] [CharZero S]
variable {n : ℕ} {p k : ℕ} (σ : S →+* S) (f : S →+* R)
variable (h : ∀ x, f (σ x) = f x ^ p)
variable (y : Fin n → S) (inj : Function.Injective (f ∘ y))
variable (W : Matrix (Fin n) (Fin n) R)
variable (v : ∀ (i j : Fin n), ∑ a, W i a * rowAt p k a.val (f (y j)) =
    f (y j) ^ i.val)
include h inj v

omit [IsDomain S] [CharZero S] in
theorem determinant : (rows σ k y).det ≠ 0 := by
  have g : W * f.mapMatrix (rows σ k y) = (Matrix.vandermonde (f ∘ y)).transpose := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [entry σ f p k h,Matrix.transpose_apply,Matrix.vandermonde_apply,
      Function.comp_apply]
    exact v i j
  have t := congrArg Matrix.det g
  rw [Matrix.det_mul,← RingHom.map_det,Matrix.det_transpose] at t
  intro e
  apply Matrix.det_vandermonde_ne_zero_iff.mpr inj
  rw [← t,e,map_zero,mul_zero]

theorem unique (c : Fin n → ℤ) (z : ∑ i, c i = 0)
    (e : step σ k (blend y c) = blend y c) :
    ∀ i, c i = 0 := by
  have b := Matrix.eq_zero_of_mulVec_eq_zero (determinant σ f h y inj W v)
    (equations σ k y c z e)
  intro i
  exact Int.cast_eq_zero (α:=S) |>.mp (congrFun b i)

end ClockNetwork.Arithmetic
