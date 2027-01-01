import HalfFockDerivative

/-! # Wick recursion on actual polynomial functions
A rule reducing a field times p to one derivative of p suffices.
We strengthen the induction to all iterated directional derivatives.
-/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 190000

private def iter : List R → Module.End ℂ P
  | [] => LinearMap.id
  | f::fs => (iter fs).comp (d f)

private theorem iter_cons (f : R) (fs : List R) (p : P) :
    iter (f::fs) p = iter fs (d f p) := rfl

@[elab_as_elim] theorem wick_induction {motive : P → Prop}
    (constant : ∀ z, motive (lit z))
    (add : ∀ p q, motive p → motive q → motive (p+q))
    (scale : ∀ c : ℂ, ∀ p, motive p → motive (c • p))
    (step : ∀ f p, motive (d f p) → motive (field f*p)) (p : P) : motive p := by
  suffices h : ∀ vs, motive (iter vs p) from h []
  induction p using polys_induction with
  | constant z =>
    intro vs
    cases vs with
    | nil => exact constant z
    | cons f fs =>
      rw [iter_cons,d_lit,map_zero]
      exact constant 0
  | add p q ih ik =>
    intro vs
    rw [map_add]
    exact add _ _ (ih vs) (ik vs)
  | step f p ih =>
    intro vs
    induction vs generalizing p with
    | nil => exact step f p (ih [f])
    | cons g gs k =>
      rw [iter_cons,d_step,map_add,map_smul]
      exact add _ _ (scale _ _ (ih gs)) (k _ (fun vs => ih (g::vs)))

#print axioms wick_induction
end ADM.Quantum.HalfFock
