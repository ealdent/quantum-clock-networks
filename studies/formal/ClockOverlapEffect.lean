import Formal.ClockOverlapQuadratic

/-! Bound the difference of two binary probabilities by varying
one real parameter in the defining inequalities for an effect.
The vectors need equal mass, and only a real overlap enters. -/
noncomputable section
namespace ClockNetwork.Overlap.Stack
open Wire Resident RingPair
open Resident.Ring (Mask turn Good bad ahead back)
variable {n m : ℕ}

open MatrixTest
variable {V : Type} [Fintype V] {A : Op V} {x y : V → ℂ}
variable {p q : ℝ}

theorem parabola (e : effect A) (a : Law.mass x = p) (b : Law.mass y = p)
    (d : (Law.inner x y).re = q) (r : ℝ) :
    2*r*(value A x - value A y) ≤ p-q + (p+q)*r^2 := by
  have t := sub_le_self (value A (add (r+1) (r-1) x y)) (e (add (r-1) (r+1) x y)).1
  have w := t.trans (e _).2
  rw [expansion,expansion,mass_add,a,b,d] at w
  linarith only [w]

theorem probability_bound (e : effect A) (a : Law.mass x = p) (b : Law.mass y = p)
    (d : (Law.inner x y).re = q) (pos : 0 < p+q) :
    (value A x - value A y)^2 ≤ p^2-q^2 := by
  have v := parabola e a b d ((value A x - value A y)/(p+q))
  have nz := ne_of_gt pos
  field_simp at v
  linarith only [v]

def scale (a : ℝ) (x : V → ℂ) := fun i => (a : ℂ) * x i

theorem weighted (A : Op V) (x : V → ℂ) (a : ℝ) :
    value A (scale a x) = a^2 * value A x := by
  have e : scale a x = add a 0 x x := by funext i; simp [scale,add]
  rw [e,expansion]
  ring

theorem scaled (x : V → ℂ) (a : ℝ) : Law.mass (scale a x) = a^2 * Law.mass x := by
  rw [← norm,weighted,norm]

theorem cross (x y : V → ℂ) (a : ℝ) :
    (Law.inner (scale a x) y).re = a * (Law.inner x y).re := by
  simp [Law.inner,scale,mul_assoc,Finset.mul_sum]

end ClockNetwork.Overlap.Stack
