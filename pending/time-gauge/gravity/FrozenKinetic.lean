import EvalKin

/-! # Differentiate a two-factor contraction

A frozen derivative either hits the uncontracted polynomial or the
single scalar coefficient produced by contracting two atoms. That
coefficient is linear in the assigned values, so it can be hit at most
once, at any order. -/
noncomputable section
namespace Wheeler.Poly
variable {L : Type} (x y : L → ℝ) (G : L → L → ℝ) (N : L → L → L)
variable (F H : Poly L)

theorem evalGamma_deriv :
    HasDerivAt (fun t : ℝ => evalGamma (fun a => x a + t * y a) G F H)
      (evalGamma x G (freeze y F) H + evalGamma x G F (freeze y H)) 0 := by
  induction F with
  | lit r => simpa only [freeze_lit, evalGamma, add_zero] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | atom a =>
    rw [freeze_atom, evalGamma, zero_add, evalGamma, ← freeze_comm]
    exact freeze_deriv x y (freeze (G a) H)
  | add p q hp hq =>
    convert hp.add hq using 1
    simp only [freeze_add, evalGamma]
    ring
  | mul p q hp hq =>
    convert (hp.mul (freeze_deriv x y q)).add ((freeze_deriv x y p).mul hq) using 1
    simp only [freeze_mul, evalGamma, zero_mul, add_zero]
    ring

theorem evalKin_deriv :
    HasDerivAt (fun t : ℝ => evalKin (fun a => x a + t * y a) G F)
      (evalKin x G (freeze y F)) 0 := by
  induction F with
  | lit | atom => exact hasDerivAt_const _ _
  | add _ _ hp hq => exact hp.add hq
  | mul p q hp hq =>
    have h := (evalGamma_deriv x y G p q).const_mul 2
    convert ((hp.mul (freeze_deriv x y q)).add ((freeze_deriv x y p).mul hq)).add h using 1
    simp only [freeze_mul, evalKin, zero_mul, add_zero]
    ring

theorem gamma_frozen_atom (a : L) :
    ev x (freeze y (delta (N a) F)) = ev x (delta (N a) (freeze y F)) +
      ev x (freeze (fun b => y (N a b)) F) := by
  induction F with
  | lit | atom => simp [delta]
  | add p q hp hq | mul p q hp hq =>
    simp only [delta_add, delta_mul, freeze_add, freeze_mul, ev_add, ev_mul, hp, hq]
    ring

theorem gamma_frozen :
    ev x (freeze y (gamma N F H)) =
      ev x (gamma N (freeze y F) H) + ev x (gamma N F (freeze y H)) +
        evalGamma x (fun a b => y (N a b)) F H := by
  induction F with
  | lit => simp [gamma, evalGamma]
  | atom a =>
    rw [gamma_atom_left, freeze_atom, ev_gamma_lit_left, zero_add, gamma_atom_left, evalGamma]
    exact gamma_frozen_atom x y N H a
  | add p q hp hq | mul p q hp hq =>
    simp only [gamma_add_left, gamma_mul_left, freeze_add, freeze_mul, evalGamma,
      ev_add, ev_mul, hp, hq]
    ring

theorem kin_frozen :
    ev x (freeze y (kin N F)) = ev x (kin N (freeze y F)) +
      evalKin x (fun a b => y (N a b)) F := by
  induction F with
  | lit | atom => simp [kin, evalKin]
  | add p q hp hq | mul p q hp hq =>
    simp only [kin_add, kin_mul, freeze_add, freeze_mul, freeze_lit, evalKin, ev_lit,
      ev_add, ev_mul, hp, hq, gamma_frozen]
    ring

/-- Carry a single-coefficient correction through all the outer
derivatives. -/
theorem iter_kin_freeze (ys : List (L → ℝ)) :
    ev x (iter ys (freeze y (kin N F))) = ev x (iter ys (kin N (freeze y F))) +
      evalKin x (fun a b => y (N a b)) (iter ys F) := by
  induction ys generalizing x with
  | nil => exact kin_frozen x y N F
  | cons z zs ih =>
    have h := freeze_deriv x z (iter zs (freeze y (kin N F)))
    simp_rw [ih] at h
    exact h.unique ((freeze_deriv x z (iter zs (kin N (freeze y F)))).add
      (evalKin_deriv x z (fun a b => y (N a b)) (iter zs F)))

#print axioms evalGamma_deriv
#print axioms evalKin_deriv
#print axioms gamma_frozen
#print axioms kin_frozen
#print axioms iter_kin_freeze
end Wheeler.Poly
