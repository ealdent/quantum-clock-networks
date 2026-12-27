import Formal.ClockRegisterModel

/-!
Invariant readouts commute with the relevant Hamiltonian.
A whole family of energy eigenvectors can be measured this way.
No restriction on the orthogonal complement is assumed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate

def Invariant (G : Operator X) (P : Meter d X) :=
  ∀ t u v, P.effect t (G u) v = P.effect t u (G v)

variable {G : Operator X} (s : SymmetricOp G)
variable (a : ℝ) (u : X → ℂ) (p : Eigen G a u)
include s p

theorem dot_after (v : X → ℂ) : dot u (G v) = (a:ℂ) * dot u v := by
  rw [s,show G u = _ from p,← dual,scaled_dot_eq,map_mul,Complex.conj_ofReal,dual]
where
  scaled_dot_eq (x y : X → ℂ) : dot x ((a:ℂ) • y) = (a:ℂ) * dot x y :=
    scaled_dot _ _ _

theorem dot_before (v : X → ℂ) : dot (G v) u = (a:ℂ)*dot v u := by
  rw [← dual,dot_after s a u p,map_mul,Complex.conj_ofReal,dual]

omit p
theorem invariant_family (F : Family (ZMod d) X) (r : ZMod d → ℝ)
    (h : ∀ i, Eigen G (r i) (F.vec i)) :
    Invariant G F.detector := by
  intro t y z
  have eq : dot (F.coefficients (G y)) (F.coefficients z) =
      dot (F.coefficients y) (F.coefficients (G z)) := by
    refine sum_congr rfl fun i _ => ?_
    simp only [Family.coefficients,dot_after s _ _ (h i),map_mul,Complex.conj_ofReal]
    ring
  change F.element _ _ _ = F.element _ _ _
  rw [Family.element,Family.element,eq,← s y z,dot_before s _ _ (h t),dot_after s _ _ (h t)]
  ring

omit s
theorem superselection (P : Meter d X) (h : Invariant G P) (t : ZMod d)
    {x y : X → ℂ} {r w : ℝ} (kx : Eigen G r x) (ky : Eigen G w y) (neq : r ≠ w) :
    P.effect t x y = 0 := by
  have z := h t x y
  have m : P.effect t ((r:ℂ) • x) y = (r:ℂ) * P.effect t x y := by
    rw [← P.adjoint]
    change conj (P.effect t y (fun a => (r:ℂ)*x a)) = _
    rw [P.scaled,map_mul,Complex.conj_ofReal,P.adjoint]
  rw [show G x = _ from kx,show G y = _ from ky,m] at z
  have k : (r:ℂ) * P.effect t x y = (w:ℂ) * P.effect t x y :=
    z.trans (P.scaled t x y w)
  exact (mul_eq_zero.mp ((sub_mul (r:ℂ) (w:ℂ) (P.effect t x y)).trans
    (sub_eq_zero.mpr k))).resolve_left (sub_ne_zero.mpr (by exact_mod_cast neq))

end ClockNetwork.Register
