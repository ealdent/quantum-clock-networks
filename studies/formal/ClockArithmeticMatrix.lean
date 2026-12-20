import Formal.ClockArithmeticOrbit

/-!
If an integer combination is fixed, subtracting it from its image
and applying the same map repeatedly produces homogeneous equations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {S R : Type} [CommRing S] [CommRing R] {n : ℕ}
def rows (σ : S →+* S) (k : ℕ) (y : Fin n → S) : Matrix (Fin n) (Fin n) S :=
  Matrix.of fun i j => if i.val = 0 then 1 else
    step σ (i.val-1) (step σ k (y j)-y j)

def rowAt (p k i : ℕ) (x : R) :=
  if i = 0 then 1 else x^(p^(i-1+k)) - x^(p^(i-1))

variable (σ : S →+* S) (f : S →+* R) (p : ℕ) (k : ℕ)
variable (h : ∀ x, f (σ x) = f x ^ p)
include h in
theorem entry (y : Fin n → S) (i j : Fin n) :
    f.mapMatrix (rows σ k y) i j = rowAt p k i.val (f (y j)) := by
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,rows,Matrix.of_apply,rowAt]
  split
  · exact map_one _
  rw [map_sub,combine,map_sub,reduce σ f h,reduce σ f h]

theorem equations (y : Fin n → S) (c : Fin n → ℤ) (z : ∑ i, c i = 0)
    (e : step σ k (blend y c) = blend y c) :
    (rows σ k y).mulVec (fun i => (c i:S)) = 0 := by
  funext i
  simp only [Matrix.mulVec,dotProduct,rows,Matrix.of_apply,Pi.zero_apply]
  by_cases a : i.val = 0
  · simp only [a,if_true,one_mul,← Int.cast_sum,z,Int.cast_zero]
  have w := congrArg (step σ (i.val-1)) (sub_eq_zero.mpr e)
  simp only [blend,map_sub,map_sum,map_mul,map_intCast,map_zero] at w
  simp only [if_neg a,map_sub,sub_mul,sum_sub_distrib]
  exact w

end ClockNetwork.Arithmetic
