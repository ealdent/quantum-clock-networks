import Formal.ClockBorn

/-!
Real two-by-two reflection blocks on any finite product basis. Fixed
points have a deterministic diagonal outcome. Commutation follows from
independent permutations and coefficients on the two sites.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Bell
open Readout

variable {X : Type} [Fintype X]

open scoped ComplexConjugate

structure Block (X : Type) where
  perm : X → X
  a : X → ℝ
  b : X → ℝ
  twice : Function.Involutive perm
  unit : ∀ x, (a x)^2 + (b x)^2 = 1
  fixed : ∀ x, b (perm x) = b x
  cancel : ∀ x, b x * (a x + a (perm x)) = 0

variable (D E : Block X)

def Block.op : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun u x := D.a x * u x + D.b x * u (D.perm x)
  map_add' u v := by funext x; simp only [Pi.add_apply]; ring
  map_smul' c u := by
    funext x; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

omit [Fintype X] in
theorem Block.value (u : X → ℂ) (x : X) :
    D.op u x = D.a x * u x + D.b x * u (D.perm x) := rfl

omit [Fintype X] in
theorem Block.square (u : X → ℂ) : D.op (D.op u) = u := by
  funext x
  have a : (D.a x:ℂ)^2 + (D.b x:ℂ)^2 = 1 := by exact_mod_cast D.unit x
  have b : (D.b x:ℂ) * ((D.a x:ℂ) + D.a (D.perm x)) = 0 := by exact_mod_cast D.cancel x
  simp only [value,D.fixed,D.twice x]
  linear_combination u x * a + u (D.perm x) * b

theorem Block.herm (u v : X → ℂ) : dot (D.op u) v = dot u (D.op v) := by
  simp only [dot,value,map_add,map_mul,Complex.conj_ofReal,add_mul,mul_add,sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  let f (x : X) := conj (u x) * ((D.b x : ℂ) * v (D.perm x))
  have t := Equiv.sum_comp (D.twice.toPerm) f
  change _ = ∑ x, f x
  rw [← t]
  refine sum_congr rfl fun x _ => ?_
  change _ = f (D.perm x)
  simp only [f,D.fixed,D.twice x]
  ring

def test := Test.mk D.op D.herm D.square

omit [Fintype X] in
def Independent : Prop :=
  (∀ x, E.perm (D.perm x) = D.perm (E.perm x)) ∧
  (∀ x, E.a (D.perm x) = E.a x) ∧ (∀ x, E.b (D.perm x) = E.b x) ∧
  (∀ x, D.a (E.perm x) = D.a x) ∧ (∀ x, D.b (E.perm x) = D.b x)

theorem together (k : Independent D E) : Together (test D) (test E) := by
  obtain ⟨f,a,b,c,d⟩ := k
  intro u
  change D.op (E.op u) = E.op (D.op u)
  funext x
  simp only [Block.value,f,a,b,c,d]
  ring

end ClockNetwork.Bell
