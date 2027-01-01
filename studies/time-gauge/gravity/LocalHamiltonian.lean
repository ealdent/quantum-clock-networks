import LocalKinetic

/-!
# Local criteria for the real Hamiltonian brackets

All hypotheses concern single integrals or two nested contractions. The
identities hold on arbitrary multilocal polynomials at the specified
evaluation. Neither a quotient by relations nor a state equation is used.
-/

namespace Wheeler.Poly

variable {L : Type} {x : L → ℝ} {N M G A : L → L → L}
  {U V W : L} {u v w S : L → L}

/-- The commutator of first derivatives is a first derivative. -/
theorem delta_delta (h : ∀ a, x (u (v a)) - x (v (u a)) = x (w a)) (p : Poly L) :
    ev x (delta u (delta v p)) - ev x (delta v (delta u p)) = ev x (delta w p) := by
  induction p with
  | lit => simp [delta]
  | atom a => exact h a
  | add p q a b =>
    simp only [delta_add, ev_add]
    linear_combination a + b
  | mul p q a b =>
    simp only [delta_mul, delta_add, ev_add, ev_mul]
    linear_combination ev x q * a + ev x p * b

/-- The sign used here gives [δ_u,K_G] = -K_A. -/
def LieAt (x : L → ℝ) (u : L → L) (G A : L → L → L) :=
  ∀ a b, x (u (G a b)) - x (G (u a) b) - x (G a (u b)) = -x (A a b)

theorem delta_gamma (h : LieAt x u G A) (p q : Poly L) :
    ev x (delta u (gamma G p q)) - ev x (gamma G (delta u p) q) -
        ev x (gamma G p (delta u q)) = -ev x (gamma A p q) := by
  induction p with
  | lit => simp [gamma_lit_left, delta_lit]
  | add p p' a b =>
    simp only [gamma_add_left, delta_add, ev_add]
    linear_combination a + b
  | mul p p' a b =>
    simp only [gamma_mul_left, delta_add, delta_mul, gamma_add_left, ev_add, ev_mul]
    linear_combination ev x p' * a + ev x p * b
  | atom a =>
    induction q with
    | lit => simp [gamma_atom_lit, delta_atom, delta_lit]
    | atom b => exact h a b
    | add q q' p t =>
      simp only [gamma_atom_add, delta_add, ev_add, ev_gamma_add_right]
      linear_combination p + t
    | mul q q' p t =>
      simp only [gamma_atom_mul, gamma_atom_add, delta_mul, delta_add, ev_add, ev_mul,
        ev_gamma_mul_right]
      linear_combination ev x q' * p + ev x q * t

theorem delta_kin (h : LieAt x u G A) (p : Poly L) :
    ev x (delta u (kin G p)) - ev x (kin G (delta u p)) = -ev x (kin A p) := by
  induction p with
  | lit => simp [kin_lit, delta_lit]
  | atom => simp [kin_atom, delta_atom]
  | add p q a b =>
    simp only [delta_add, kin_add, ev_add]
    linear_combination a + b
  | mul p q a b =>
    simp only [delta_mul, delta_add, kin_mul, kin_add, ev_add, ev_mul, ev_lit, ev_delta_lit]
    linear_combination ev x q * a + ev x p * b + 2 * delta_gamma h p q

/-- Change of the potential together with the kinetic operator. -/
theorem delta_H (h : LieAt x u G A) (e : x (u U) = -x W) (p : Poly L) :
    ev x (delta u (H G U p)) - ev x (H G U (delta u p)) = -ev x (H A W p) := by
  simp only [H, delta_add, delta_mul, ev_add, ev_mul, ev_delta_lit, ev_lit,
    ev_delta_atom, ev_atom, e]
  linear_combination -delta_kin h p

theorem delta_delta_iff :
    (∀ p : Poly L, ev x (delta u (delta v p)) - ev x (delta v (delta u p)) =
      ev x (delta w p)) ↔ ∀ a, x (u (v a)) - x (v (u a)) = x (w a) :=
  ⟨fun h a => h (atom a), delta_delta⟩

/-- The mixed bracket already detects a wrong potential on 1 and a
wrong transformation of the kinetic contraction on a product of two atoms. -/
theorem delta_H_iff :
    (∀ p : Poly L, ev x (delta u (H G U p)) - ev x (H G U (delta u p)) =
      -ev x (H A W p)) ↔ x (u U) = -x W ∧ LieAt x u G A := by
  constructor
  · intro all
    have e : x (u U) = -x W := by
      simpa [H, delta, kin, gamma] using all (lit 1)
    refine ⟨e, fun a b => ?_⟩
    have z := all (mul (atom a) (atom b))
    simp only [H, delta_mul, delta_add, delta_lit, delta_atom, kin_mul, kin_add, kin_atom,
      gamma_atom_atom, ev_add, ev_mul, ev_atom, ev_lit, e] at z
    linear_combination -z / 2
  · rintro ⟨e, h⟩
    exact delta_H h e

/-- The field-dependent shift is determined at one atom by the
antisymmetrized kinetic-potential contraction. -/
def CrossAt (x : L → ℝ) (N M : L → L → L) (U V : L) (S : L → L) :=
  ∀ a, 2 * (x (M U a) - x (N V a)) = x (S a)

theorem cross (h : CrossAt x N M U V S) (p : Poly L) :
    2 * (ev x (gamma M (atom U) p) - ev x (gamma N (atom V) p)) = ev x (delta S p) := by
  induction p with
  | lit => simp
  | atom a => exact h a
  | add p q a b =>
    simp only [ev_gamma_add_right, ev_delta_add]
    linear_combination a + b
  | mul p q a b =>
    simp only [ev_gamma_mul_right, ev_delta_mul]
    linear_combination ev x q * a + ev x p * b

/-- Before imposing the kinetic relation, the only remaining term in the
Hamiltonian commutator is its kinetic commutator. -/
theorem HH_defect (h : CrossAt x N M U V S) (p : Poly L) :
    ev x (H N U (H M V p)) - ev x (H M V (H N U p)) - ev x (delta S p) =
      ev x (kin N (kin M p)) - ev x (kin M (kin N p)) := by
  simp only [H, kin_add, kin_mul, ev_add, ev_mul, ev_lit, ev_atom, ev_kin_lit, ev_kin_atom,
    ev_gamma_lit_left]
  linear_combination cross h p

/-- Two Hamiltonians close on polynomials of every degree. -/
theorem HH (n : SymAt x N) (m : SymAt x M) (t : TripleAt x N M)
    (h : CrossAt x N M U V S) (p : Poly L) :
    ev x (H N U (H M V p)) - ev x (H M V (H N U p)) = ev x (delta S p) := by
  apply sub_eq_zero.mp
  rw [HH_defect h, kin_kin n m t, sub_self]

/-- Version for symmetric atoms and the usual cyclic sum. -/
theorem HH_cyclic (n : ∀ a b, N a b = N b a) (m : ∀ a b, M a b = M b a)
    (t : CyclicAt x N M) (h : CrossAt x N M U V S) (p : Poly L) :
    ev x (H N U (H M V p)) - ev x (H M V (H N U p)) = ev x (delta S p) := by
  apply sub_eq_zero.mp
  rw [HH_defect h, kin_kin_cyclic n m t, sub_self]

/-- Exact test for the full normal-normal bracket. Checking single atoms
and degree-three products suffices, and both conditions are necessary. -/
theorem HH_iff (n : SymAt x N) (m : SymAt x M) :
    (∀ p : Poly L, ev x (H N U (H M V p)) - ev x (H M V (H N U p)) = ev x (delta S p)) ↔
      CrossAt x N M U V S ∧ TripleAt x N M := by
  constructor
  · intro all
    have h : CrossAt x N M U V S := by
      intro a
      have e := all (atom a)
      simp only [H, kin_add, kin_mul, kin_atom, kin_lit, gamma_lit_left, ev_add,
        ev_mul, ev_lit, ev_atom, ev_gamma_atom_atom, ev_delta_atom] at e
      linear_combination e
    refine ⟨h, (kin_kin_iff n m).mp fun p => ?_⟩
    apply sub_eq_zero.mp
    rw [← HH_defect h, all, sub_self]
  · rintro ⟨h, t⟩
    exact HH n m t h

#print axioms delta_delta
#print axioms delta_gamma
#print axioms delta_kin
#print axioms delta_H
#print axioms delta_delta_iff
#print axioms delta_H_iff
#print axioms cross
#print axioms HH_defect
#print axioms HH
#print axioms HH_cyclic
#print axioms HH_iff
end Wheeler.Poly
