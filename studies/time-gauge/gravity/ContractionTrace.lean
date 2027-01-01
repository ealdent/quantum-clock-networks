import EvalKin
import MetricOperators

/-!
# Differentiating the inserted contraction

A change of the symbol contributes a trace against the ordinary mixed
Hessian. Each of the two changes of atom momentum contributes a trace
against the diagonal Hessian of a frozen derivative. These traces are
algebraic and finite rank. No trace on local Hessians is assumed.
-/

noncomputable section
namespace Wheeler.Calculus
open Poly
variable {Q L V P : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]
variable (C : Calculus Q L V P) (q : Q) (v : V)

/-- A mixed second derivative in which one of the two momentum factors is
replaced by the Hessian of its atom evaluated in direction `v`. -/
def diagonalLeg : Poly L → V →ₗ[ℝ] P
  | lit _ | atom _ => 0
  | add F G => diagonalLeg F + diagonalLeg G
  | mul F G =>
      (C.val q G • diagonalLeg F + C.val q F • diagonalLeg G) +
        ((C.pair (C.grad q F)).smulRight (C.diagonal q G v) +
          (C.pair (C.grad q G)).smulRight (C.diagonal q F v))

theorem diagonalLeg_apply (F : Poly L) (w : V) :
    C.diagonalLeg q v F w = C.diagonal q (freeze (C.dirAt q w) F) v := by
  induction F with
  | lit | atom => rfl
  | add _ _ h k => simp only [diagonalLeg, freeze_add, diagonal, LinearMap.add_apply, h, k]
  | mul _ _ h k =>
    simp only [diagonalLeg, freeze_mul, diagonal, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, val_freeze, h, k]
    rw [add_add_add_comm]
    congr 1
    exact add_comm _ _

/-- On a pair of atoms, symmetry of the inserted derivative follows from
the normal's variation law. This uses no symmetry of B outside the span
of the atom momenta. -/
theorem evalGamma_dirAt (n : C.Normal) (q : Q) (v : V) (F G : Poly L) (B : P →ₗ[ℝ] V)
    (hB : ∀ p r, n.dA q v p r = C.pair p (B r)) :
    2 * evalGamma (C.value q) (fun a b => C.dirAt q v (n.N a b)) F G =
      C.pair (C.grad q F) (B (C.grad q G)) + C.pair (C.grad q G) (B (C.grad q F)) +
      2 * (C.pair (C.grad q F) (n.A q (C.diagonal q G v)) +
        C.pair (C.grad q G) (n.A q (C.diagonal q F v))) := by
  induction F with
  | lit => simp [evalGamma, grad, diagonal]
  | atom a =>
    induction G with
    | lit => simp [evalGamma, grad, diagonal]
    | atom b =>
      simp only [evalGamma, freeze_atom, ev_lit, dirAt, grad, diagonal, n.diff]
      rw [← hB, ← hB, n.dA_symm q v b a, (n.sym q).symm (C.hessian q a v),
        (n.sym q).symm (C.hessian q b v)]
      ring
    | add _ _ h k =>
      simp only [evalGamma, freeze_add, ev_add, grad, diagonal, map_add,
        LinearMap.add_apply] at h k ⊢
      linear_combination h + k
    | mul f g h k =>
      simp only [evalGamma, freeze_mul, ev_add, ev_mul, grad, diagonal, val, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h k ⊢
      linear_combination ev (C.value q) g * h + ev (C.value q) f * k
  | add _ _ h k =>
    simp only [evalGamma, grad, diagonal, map_add, LinearMap.add_apply]
    linear_combination h + k
  | mul f g h k =>
    simp only [evalGamma, grad, diagonal, val, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    linear_combination ev (C.value q) g * h + ev (C.value q) f * k

/-- Split the directional coefficient of the kinetic operator into its
two finite-rank traces. The factor two is the sum over both differentiated
momentum legs. -/
theorem evalKin_dirAt_trace (n : C.Normal) (q : Q) (v : V) (F : Poly L) (B : P →ₗ[ℝ] V)
    (hB : ∀ p r, n.dA q v p r = C.pair p (B r)) :
    ∃ b a : ℝ, TraceAt B (C.mixed q F) b ∧ TraceAt (n.A q) (C.diagonalLeg q v F) a ∧
      evalKin (C.value q) (fun i j => C.dirAt q v (n.N i j)) F = b + 2 * a := by
  induction F with
  | lit | atom => exact ⟨0, 0, TraceAt.zero _, TraceAt.zero _, by simp [evalKin]⟩
  | add _ _ h k =>
    obtain ⟨_, _, hf, af, ef⟩ := h
    obtain ⟨_, _, hg, ag, eg⟩ := k
    refine ⟨_, _, hf.add hg, af.add ag, ?_⟩
    rw [evalKin, ef, eg]
    ring
  | mul f g h k =>
    obtain ⟨_, _, hf, af, ef⟩ := h
    obtain ⟨_, _, hg, ag, eg⟩ := k
    have hb := ((hf.smul (C.val q g)).add (hg.smul (C.val q f))).add
      ((TraceAt.one B (C.pair (C.grad q f)) (C.grad q g)).add
        (TraceAt.one B (C.pair (C.grad q g)) (C.grad q f)))
    have ha := ((af.smul (C.val q g)).add (ag.smul (C.val q f))).add
      ((TraceAt.one (n.A q) (C.pair (C.grad q f)) (C.diagonal q g v)).add
        (TraceAt.one (n.A q) (C.pair (C.grad q g)) (C.diagonal q f v)))
    refine ⟨_, _, hb, ha, ?_⟩
    rw [evalKin, ef, eg, C.evalGamma_dirAt n q v f g B hB]
    unfold val
    ring

/-- Vanishing uses only the mixed Hessian of the original polynomial and
the diagonal Hessians of its frozen first derivatives at this point. -/
theorem evalKin_dirAt_zero (n : C.Normal) (q : Q) (v : V) (F : Poly L) (B : P →ₗ[ℝ] V)
    (hB : ∀ p r, n.dA q v p r = C.pair p (B r))
    (hm : C.mixed q F = 0)
    (hd : ∀ w, C.diagonal q (freeze (C.dirAt q w) F) = 0) :
    evalKin (C.value q) (fun a b => C.dirAt q v (n.N a b)) F = 0 := by
  obtain ⟨b, a, hb, ha, he⟩ := C.evalKin_dirAt_trace n q v F B hB
  have hleg : C.diagonalLeg q v F = 0 := by
    ext w
    rw [diagonalLeg_apply, hd]
    rfl
  rw [hm] at hb
  rw [hleg] at ha
  rw [he, hb.unique (TraceAt.zero _), ha.unique (TraceAt.zero _), mul_zero, add_zero]

#print axioms diagonalLeg_apply
#print axioms evalGamma_dirAt
#print axioms evalKin_dirAt_trace
#print axioms evalKin_dirAt_zero
end Wheeler.Calculus
