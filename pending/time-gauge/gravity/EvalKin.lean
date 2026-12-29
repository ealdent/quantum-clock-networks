import FrozenDirections

/-!
# Evaluation of polynomial contractions with real coefficients

The pair coefficient may itself be a directional derivative at one point.
Only the values of the undifferentiated factors use the evaluation `x`.
-/

noncomputable section
namespace Wheeler.Poly

variable {L : Type}

def evalGamma (x : L → ℝ) (G : L → L → ℝ) : Poly L → Poly L → ℝ
  | lit _, _ => 0
  | atom a, H => ev x (freeze (G a) H)
  | add F H, K => evalGamma x G F K + evalGamma x G H K
  | mul F H, K => evalGamma x G F K * ev x H + ev x F * evalGamma x G H K

def evalKin (x : L → ℝ) (G : L → L → ℝ) : Poly L → ℝ
  | lit _ | atom _ => 0
  | add F H => evalKin x G F + evalKin x G H
  | mul F H => evalKin x G F * ev x H + ev x F * evalKin x G H + 2 * evalGamma x G F H

theorem evalGamma_eq (x : L → ℝ) (N : L → L → L) (F H : Poly L) :
    evalGamma x (fun a b => x (N a b)) F H = ev x (gamma N F H) := by
  induction F with
  | lit => rfl
  | atom a =>
    change ev x (freeze (fun b => x (N a b)) H) = ev x (delta (N a) H)
    induction H <;> simp only [freeze_lit, freeze_atom, freeze_add, freeze_mul, ev_lit, ev_add,
      ev_mul, ev_delta_lit, ev_delta_atom, ev_delta_add, ev_delta_mul, *]
  | add _ _ h k => rw [evalGamma, ev_gamma_add_left, h, k]
  | mul _ _ h k => rw [evalGamma, ev_gamma_mul_left, h, k]

theorem evalKin_eq (x : L → ℝ) (N : L → L → L) (F : Poly L) :
    evalKin x (fun a b => x (N a b)) F = ev x (kin N F) := by
  induction F with
  | lit | atom => rfl
  | add _ _ h k => rw [evalKin, ev_kin_add, h, k]
  | mul _ _ h k => rw [evalKin, ev_kin_mul, h, k, evalGamma_eq]

#print axioms evalGamma_eq
#print axioms evalKin_eq

end Wheeler.Poly
