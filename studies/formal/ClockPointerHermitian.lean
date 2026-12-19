import Formal.ClockPointerAdjoint

/-!
Self-adjointness of the clock, field and interaction terms together.
The result applies even to states outside the low energy subspace.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Token Circle OrderBell EdgeBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

theorem inner_clock {B : Type} [Fintype B] (f : Policy (graph n) B)
    (u v : Wall.Space n q B → ℂ) : ∀ I : Fintype (Wall.Space n q B),
    @Readout.dot _ I u (Wall.H f v) = @Readout.dot _ I (Wall.H f u) v := by
  let std : Fintype (Wall.Space n q B) := inferInstance
  intro I
  have k := Subsingleton.elim I std
  subst I
  exact Laplacian.hermitian (Wall.Bond f) (Wall.price f) (fun _ _ m => m.symm) u v

variable (M : Bell.Experiment (StateSpace n q)) (L R : Ket Label)
variable (w u : Joint (StateSpace n q))

theorem inner_base : inner w (baseOp u) = inner (baseOp w) u :=
  sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    inner_clock (fixed (graph n)) (w i j) (u i j) (inferInstance : Fintype (StateSpace n q))

theorem hermitian : inner w (operator M L R u) = inner (operator M L R w) u := by
  rw [← inner_dress w _ M, ← inner_dress (operator M L R w) u M,operator,operator]
  dsimp only
  rw [recover,recover,inner_add,inner_add,inner_add_left,inner_add_left,
    inner_base,inner_pin,← inner_reflect (dress M w) (reflect _),reflect_twice,
    inner_pin,← inner_reflect (reflect _) (dress M u),reflect_twice]

theorem complex_linear (a b : ℂ) :
    operator M L R (a • w + b • u) = a • operator M L R w + b • operator M L R u :=
  linear_action w u _ (hermitian M L R) a b

end ClockNetwork.Notebook
