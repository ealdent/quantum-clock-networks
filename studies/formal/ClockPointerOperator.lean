import Formal.ClockPointerForm

/-!
The concrete Hamiltonian consists of the clock term and two
register terms, conjugated by independent local changes of basis.
Compute its expectation and prove the stationary equation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Token Circle OrderBell
variable (M : Bell.Experiment (StateSpace n q)) (L R : Ket Label)
variable (w : Joint (StateSpace n q))
def baseOp := fun i j => Wall.H (fixed (graph n)) (w i j)

def operator :=
  let v := dress M w
  dress M (baseOp v + (pin v L + reflect (pin (reflect v) R)))

theorem from_base {X : Type} [Fintype X] (u : Joint X) (a : Vector X → Vector X)
    (h : Law X) (p : ∀ v, (Readout.dot v (a v)).re = weight v + h.value v) :
    form u (fun i j => a (u i j)) = total u + core u h := by
  simp only [form,p,sum_add_distrib,total,core]

theorem current {B : Type} [Fintype B] (f : Policy (graph n) B) (v : Wall.Space n q B → ℂ) :
    ∀ I : Fintype (Wall.Space n q B), (@Readout.dot _ I v (Wall.H f v)).re =
      @weight _ I v + Wall.energy f v := by
  let std : Fintype (Wall.Space n q B) := inferInstance
  intro I
  have k := Subsingleton.elim I std
  subst I
  exact Wall.expectation f v

theorem clock_term (e : (n:ZMod q) ≠ 0) : form w (baseOp w) = total w + core w (ringLaw e) := by
  exact from_base w (Wall.H (fixed (graph n))) (ringLaw e)
    fun v => current (fixed (graph n)) v (inferInstance : Fintype (StateSpace n q))

theorem expectation (e : (n:ZMod q) ≠ 0) :
    form w (operator M L R w) = total w + energy M (ringLaw e) L R w := by
  rw [← dressed w _ M,operator]
  dsimp only
  rw [recover,plus,plus,clock_term _ e,expected,← reflected (dress M w)
    (reflect (pin (reflect (dress M w)) R)),reflect_twice,expected,unitary,energy,bare]
  ring

theorem stationary (e : (n:ZMod q) ≠ 0) :
    operator M L R w = w ↔ energy M (ringLaw e) L R w = 0 := by
  constructor
  · intro k
    have d := expectation M L R w e
    rw [k,self] at d
    linarith
  intro k
  have d := k
  rw [energy,bare,add_eq_zero_iff_of_nonneg (core_nn ..)
    (add_nonneg (field_nn ..) (field_nn ..)),core_zero,add_eq_zero_iff_of_nonneg
    (field_nn ..) (field_nn ..)] at d
  obtain ⟨c,f,g⟩ := d
  have h : baseOp (dress M w) = dress M w :=
    funext fun i => funext fun j => Wall.eig _ e (c i j)
  unfold operator
  dsimp only
  rw [h,vanishes _ _ f,vanishes _ _ g,show reflect (0 : Joint (StateSpace n q)) = 0 from rfl,
    add_zero,add_zero,recover]

end ClockNetwork.Notebook
