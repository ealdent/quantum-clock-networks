import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Algebra of products of integrated local expressions

An atom is one local integral. The kinetic rule contracts two different
factors and sets the contact term on a single atom to zero. These are
expression rules. Passing to functions requires a separate argument
that relations between expressions are preserved.
-/

namespace Wheeler

inductive Poly (L : Type) where
  | lit (r : ℝ)
  | atom (a : L)
  | add (a b : Poly L)
  | mul (a b : Poly L)

namespace Poly

variable {L : Type}

/-- Evaluate a polynomial from values of its local integrals. -/
noncomputable def ev (x : L → ℝ) : Poly L → ℝ
  | lit r => r
  | atom a => x a
  | add p q => ev x p + ev x q
  | mul p q => ev x p * ev x q

/-- Extend the change of an atom by the Leibniz rule. -/
def delta (u : L → L) : Poly L → Poly L
  | lit _ => lit 0
  | atom a => atom (u a)
  | add p q => add (delta u p) (delta u q)
  | mul p q => add (mul (delta u p) q) (mul p (delta u q))

/-- The two-factor contraction, with the order of its inputs preserved. -/
def gamma (G : L → L → L) : Poly L → Poly L → Poly L
  | lit _, _ => lit 0
  | atom a, q => delta (G a) q
  | add p q, r => add (gamma G p r) (gamma G q r)
  | mul p q, r => add (mul (gamma G p r) q) (mul p (gamma G q r))

/-- The second-order rule with vanishing contact term on each atom. -/
def kin (G : L → L → L) : Poly L → Poly L
  | lit _ => lit 0
  | atom _ => lit 0
  | add p q => add (kin G p) (kin G q)
  | mul p q => add (add (mul (kin G p) q) (mul p (kin G q))) (mul (lit 2) (gamma G p q))

/-- Real Hamiltonian in units with ℏ = 1. -/
def H (G : L → L → L) (U : L) (p : Poly L) : Poly L :=
  add (mul (lit (-1)) (kin G p)) (mul (atom U) p)

variable (x : L → ℝ) (u : L → L) (G : L → L → L) (a b : L)
  (p q r : Poly L) (t : ℝ)

@[simp] theorem ev_lit : ev x (lit t) = t := rfl
@[simp] theorem ev_atom : ev x (atom a) = x a := rfl
@[simp] theorem ev_add : ev x (add p q) = ev x p + ev x q := rfl
@[simp] theorem ev_mul : ev x (mul p q) = ev x p * ev x q := rfl

theorem delta_lit : delta u (lit t) = lit 0 := rfl
theorem delta_atom : delta u (atom a) = atom (u a) := rfl
theorem delta_add : delta u (add p q) = add (delta u p) (delta u q) := rfl
theorem delta_mul : delta u (mul p q) = add (mul (delta u p) q) (mul p (delta u q)) := rfl

theorem gamma_lit_left : gamma G (lit t) p = lit 0 := rfl
theorem gamma_atom_left : gamma G (atom a) p = delta (G a) p := rfl
theorem gamma_atom_lit : gamma G (atom a) (lit t) = lit 0 := rfl
theorem gamma_atom_atom : gamma G (atom a) (atom b) = atom (G a b) := rfl
theorem gamma_atom_add : gamma G (atom a) (add p q) =
    add (gamma G (atom a) p) (gamma G (atom a) q) := rfl
theorem gamma_atom_mul : gamma G (atom a) (mul p q) =
    add (mul (gamma G (atom a) p) q) (mul p (gamma G (atom a) q)) := rfl
theorem gamma_add_left : gamma G (add p q) r = add (gamma G p r) (gamma G q r) := rfl
theorem gamma_mul_left : gamma G (mul p q) r =
    add (mul (gamma G p r) q) (mul p (gamma G q r)) := rfl

theorem kin_lit : kin G (lit t) = lit 0 := rfl
theorem kin_atom : kin G (atom a) = lit 0 := rfl
theorem kin_add : kin G (add p q) = add (kin G p) (kin G q) := rfl
theorem kin_mul : kin G (mul p q) =
    add (add (mul (kin G p) q) (mul p (kin G q))) (mul (lit 2) (gamma G p q)) := rfl

@[simp] theorem ev_delta_lit : ev x (delta u (lit t)) = 0 := rfl
@[simp] theorem ev_delta_atom : ev x (delta u (atom a)) = x (u a) := rfl
@[simp] theorem ev_delta_add : ev x (delta u (add p q)) = ev x (delta u p) + ev x (delta u q) := rfl
@[simp] theorem ev_delta_mul : ev x (delta u (mul p q)) =
    ev x (delta u p) * ev x q + ev x p * ev x (delta u q) := rfl

@[simp] theorem ev_gamma_lit_left : ev x (gamma G (lit t) p) = 0 := rfl
@[simp] theorem ev_gamma_atom_atom : ev x (gamma G (atom a) (atom b)) = x (G a b) := rfl
@[simp] theorem ev_gamma_add_left : ev x (gamma G (add p q) r) =
    ev x (gamma G p r) + ev x (gamma G q r) := rfl
@[simp] theorem ev_gamma_mul_left : ev x (gamma G (mul p q) r) =
    ev x (gamma G p r) * ev x q + ev x p * ev x (gamma G q r) := rfl

@[simp] theorem ev_gamma_lit_right : ev x (gamma G p (lit t)) = 0 := by
  induction p <;> simp [gamma, *]

@[simp] theorem ev_gamma_add_right : ev x (gamma G p (add q r)) =
    ev x (gamma G p q) + ev x (gamma G p r) := by
  induction p <;> simp only [gamma, ev_lit, ev_mul, ev_add, ev_delta_add, *] <;> ring

@[simp] theorem ev_gamma_mul_right : ev x (gamma G p (mul q r)) =
    ev x (gamma G p q) * ev x r + ev x q * ev x (gamma G p r) := by
  induction p <;> simp only [gamma, ev_lit, ev_mul, ev_add, ev_delta_mul, *] <;> ring

@[simp] theorem ev_kin_lit : ev x (kin G (lit t)) = 0 := rfl
@[simp] theorem ev_kin_atom : ev x (kin G (atom a)) = 0 := rfl
@[simp] theorem ev_kin_add : ev x (kin G (add p q)) = ev x (kin G p) + ev x (kin G q) := rfl
@[simp] theorem ev_kin_mul : ev x (kin G (mul p q)) =
    ev x (kin G p) * ev x q + ev x p * ev x (kin G q) + 2 * ev x (gamma G p q) := rfl

@[simp] theorem ev_H (U : L) : ev x (H G U p) = -ev x (kin G p) + x U * ev x p := by
  simp [H]

/-- Only symmetry at this evaluation is required for the extended contraction. -/
def SymAt (x : L → ℝ) (G : L → L → L) := ∀ a b, x (G a b) = x (G b a)

theorem ev_gamma_symm {x : L → ℝ} {G : L → L → L} (h : SymAt x G) (A B : Poly L) :
    ev x (gamma G A B) = ev x (gamma G B A) := by
  induction A with
  | lit => simp
  | atom a =>
    induction B with
    | lit => simp
    | atom b => exact h _ _
    | add _ _ u v => rw [ev_gamma_add_right, ev_gamma_add_left, u, v]
    | mul _ _ u v => rw [ev_gamma_mul_right, ev_gamma_mul_left, u, v]
  | add _ _ u v => rw [ev_gamma_add_left, ev_gamma_add_right, u, v]
  | mul _ _ u v => rw [ev_gamma_mul_left, ev_gamma_mul_right, u, v]

#print axioms ev_gamma_add_right
#print axioms ev_gamma_mul_right
#print axioms ev_gamma_symm
end Poly
end Wheeler
