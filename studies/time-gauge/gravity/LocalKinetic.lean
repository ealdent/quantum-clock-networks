import MultiLocal

/-!
# Commutator of the two kinetic operators

The three possible pairs in a product of three factors produce a
three-argument identity. Its extension to products controls the defect of
the second-order product rule. All equalities below refer to a single
evaluation x. Equal values of atoms need not remain equal after contraction.
-/

namespace Wheeler.Poly

variable {L : Type} {x : L → ℝ} {N M : L → L → L}

/-- The order of each inner pair is the order in a product a b c. -/
def TripleAt (x : L → ℝ) (N M : L → L → L) :=
  ∀ a b c, x (N a (M b c)) + x (N b (M a c)) + x (N c (M a b)) =
    x (M a (N b c)) + x (M b (N a c)) + x (M c (N a b))

/-- The more usual cyclic order. -/
def CyclicAt (x : L → ℝ) (N M : L → L → L) :=
  ∀ a b c, x (N a (M b c)) + x (N b (M c a)) + x (N c (M a b)) =
    x (M a (N b c)) + x (M b (N c a)) + x (M c (N a b))

/-- Symmetry after the outer contraction suffices to pass between orders. -/
theorem CyclicAt.triple (h : CyclicAt x N M)
    (nm : ∀ a b c, x (N a (M b c)) = x (N a (M c b)))
    (mn : ∀ a b c, x (M a (N b c)) = x (M a (N c b))) : TripleAt x N M := by
  intro a b c
  rw [nm b a c, mn b a c]
  exact h a b c

noncomputable def three (x : L → ℝ) (N M : L → L → L) (p q r : Poly L) :=
  ev x (gamma N (gamma M q r) p) + ev x (gamma N (gamma M p r) q) +
    ev x (gamma N (gamma M p q) r)

noncomputable def obstruction (x : L → ℝ) (N M : L → L → L) (p q r : Poly L) :=
  three x N M p q r - three x M N p q r

theorem obstruction_mul (x : L → ℝ) (N M : L → L → L) (p q r s : Poly L) :
    obstruction x N M (mul p q) r s =
      obstruction x N M p r s * ev x q + ev x p * obstruction x N M q r s := by
  simp only [obstruction, three, gamma_mul_left, ev_gamma_mul_right, ev_gamma_add_left,
    ev_add, ev_mul]
  ring

theorem obstruction_middle (n : SymAt x N) (m : SymAt x M) (a : L) (p q r : Poly L) :
    obstruction x N M (atom a) (mul p q) r =
      obstruction x N M (atom a) p r * ev x q + ev x p * obstruction x N M (atom a) q r := by
  simp only [obstruction, three, gamma_mul_left, gamma_atom_mul, ev_gamma_mul_right,
    ev_gamma_add_left, ev_add, ev_mul]
  simp only [ev_gamma_symm n, ev_gamma_symm m]
  ring

theorem obstruction_last (n : SymAt x N) (m : SymAt x M) (a b : L) (p q : Poly L) :
    obstruction x N M (atom a) (atom b) (mul p q) =
      obstruction x N M (atom a) (atom b) p * ev x q +
        ev x p * obstruction x N M (atom a) (atom b) q := by
  simp only [obstruction, three, gamma_atom_mul, ev_gamma_mul_right,
    ev_gamma_add_left, ev_gamma_mul_left]
  simp only [ev_gamma_symm n, ev_gamma_symm m]
  ring

/-- Reduce each earlier argument to an atom before expanding a later one.
This works directly on syntax without rewriting inside a kinetic operator
using equality at x. -/
theorem obstruction_zero (n : SymAt x N) (m : SymAt x M) (h : TripleAt x N M)
    (p q r : Poly L) : obstruction x N M p q r = 0 := by
  induction p with
  | lit => simp [obstruction, three, gamma_lit_left]
  | add p p' u v =>
    rw [show obstruction x N M (add p p') q r =
        obstruction x N M p q r + obstruction x N M p' q r by
      simp only [obstruction, three, gamma_add_left, ev_gamma_add_right, ev_add]
      ring, u, v, add_zero]
  | mul _ _ u v => rw [obstruction_mul, u, v, zero_mul, mul_zero, add_zero]
  | atom a =>
    induction q with
    | lit => simp [obstruction, three, gamma_lit_left, gamma_atom_lit]
    | add q q' u v =>
      rw [show obstruction x N M (atom a) (add q q') r =
          obstruction x N M (atom a) q r + obstruction x N M (atom a) q' r by
        simp only [obstruction, three, gamma_add_left, gamma_atom_add, ev_gamma_add_right, ev_add]
        ring, u, v, add_zero]
    | mul _ _ u v => rw [obstruction_middle n m, u, v, zero_mul, mul_zero, add_zero]
    | atom b =>
      induction r with
      | lit => simp [obstruction, three, gamma_atom_lit]
      | add r r' u v =>
        rw [show obstruction x N M (atom a) (atom b) (add r r') =
            obstruction x N M (atom a) (atom b) r + obstruction x N M (atom a) (atom b) r' by
          simp only [obstruction, three, gamma_atom_add, ev_gamma_add_right, ev_gamma_add_left]
          ring, u, v, add_zero]
      | mul _ _ u v => rw [obstruction_last n m, u, v, zero_mul, mul_zero, add_zero]
      | atom c =>
        simp only [obstruction, three, gamma_atom_atom, ev_atom]
        rw [n _ a, n _ b, n _ c, m _ a, m _ b, m _ c, h a b c, sub_self]

/-- The failure of K_N to differentiate the M-contraction. -/
noncomputable def correction (x : L → ℝ) (N M : L → L → L) (p q : Poly L) :=
  ev x (kin N (gamma M p q)) - ev x (gamma M (kin N p) q) -
    ev x (gamma M p (kin N q))

noncomputable def mismatch (x : L → ℝ) (N M : L → L → L) (p q : Poly L) :=
  correction x N M p q - correction x M N p q

/-- The only extra term in the product rule is twice the obstruction. -/
theorem mismatch_mul (n : SymAt x N) (m : SymAt x M) (p q r : Poly L) :
    mismatch x N M (mul p q) r =
      mismatch x N M p r * ev x q + ev x p * mismatch x N M q r +
        2 * obstruction x N M p q r := by
  simp only [mismatch, correction, obstruction, three, kin_mul, gamma_mul_left, ev_kin_add,
    ev_gamma_add_left, ev_mul, ev_add, ev_lit, ev_gamma_lit_left]
  simp only [ev_gamma_symm n, ev_gamma_symm m]
  ring

theorem mismatch_right (n : SymAt x N) (m : SymAt x M) (a : L) (p q : Poly L) :
    mismatch x N M (atom a) (mul p q) =
      mismatch x N M (atom a) p * ev x q + ev x p * mismatch x N M (atom a) q +
        2 * obstruction x N M (atom a) p q := by
  simp only [mismatch, correction, obstruction, three, kin_mul, kin_atom, gamma_atom_mul,
    gamma_atom_add, gamma_atom_lit, ev_kin_add, ev_gamma_lit_left, ev_mul, ev_add, ev_lit]
  simp only [ev_gamma_symm n, ev_gamma_symm m]
  ring

theorem correction_symm (n : SymAt x N) (m : SymAt x M) (h : TripleAt x N M) (p q : Poly L) :
    mismatch x N M p q = 0 := by
  induction p with
  | lit => simp [mismatch, correction, gamma_lit_left, kin_lit]
  | add p p' u v =>
    rw [show mismatch x N M (add p p') q =
        mismatch x N M p q + mismatch x N M p' q by
      simp only [mismatch, correction, gamma_add_left, kin_add, ev_add]
      ring, u, v, add_zero]
  | mul p p' u v =>
    rw [mismatch_mul n m, u, v, obstruction_zero n m h, zero_mul, mul_zero, mul_zero,
      add_zero, add_zero]
  | atom a =>
    induction q with
    | lit => simp [mismatch, correction, gamma_atom_lit, kin_atom, kin_lit]
    | atom => simp [mismatch, correction, gamma_atom_atom, kin_atom]
    | add p q u v =>
      rw [show mismatch x N M (atom a) (add p q) =
          mismatch x N M (atom a) p + mismatch x N M (atom a) q by
        simp only [mismatch, correction, gamma_atom_add, kin_add, ev_gamma_add_right, ev_add]
        ring, u, v, add_zero]
    | mul p q u v =>
      rw [mismatch_right n m, u, v, obstruction_zero n m h, zero_mul, mul_zero, mul_zero,
        add_zero, add_zero]

theorem kin_product (x : L → ℝ) (N M : L → L → L) (p q : Poly L) :
    ev x (kin N (kin M (mul p q))) - ev x (kin M (kin N (mul p q))) =
      (ev x (kin N (kin M p)) - ev x (kin M (kin N p))) * ev x q +
      ev x p * (ev x (kin N (kin M q)) - ev x (kin M (kin N q))) +
      2 * mismatch x N M p q := by
  simp only [mismatch, correction, kin_mul, kin_add, ev_mul, ev_add, ev_lit, ev_kin_lit,
    ev_gamma_lit_left]
  ring

/-- Kinetic operators commute on every product, proved directly at x. -/
theorem kin_kin (n : SymAt x N) (m : SymAt x M) (h : TripleAt x N M) (p : Poly L) :
    ev x (kin N (kin M p)) = ev x (kin M (kin N p)) := by
  induction p with
  | lit => rfl
  | atom => rfl
  | add _ _ u v => simp only [kin_add, ev_add, u, v]
  | mul p q u v =>
    apply sub_eq_zero.mp
    rw [kin_product, u, v, correction_symm n m h, sub_self, sub_self]
    ring

/-- Standard cyclic form for symmetric contraction maps. -/
theorem kin_kin_cyclic (n : ∀ a b, N a b = N b a) (m : ∀ a b, M a b = M b a)
    (h : CyclicAt x N M) (p : Poly L) :
    ev x (kin N (kin M p)) = ev x (kin M (kin N p)) :=
  kin_kin (fun a b => congrArg x (n a b)) (fun a b => congrArg x (m a b))
    (h.triple (fun _ b c => by rw [m b c]) (fun _ b c => by rw [n b c])) p

/-- Degree three is already a complete test. The ordered identity follows
from applying the commutator to (a b) c. -/
theorem kin_kin_iff (n : SymAt x N) (m : SymAt x M) :
    (∀ p : Poly L, ev x (kin N (kin M p)) = ev x (kin M (kin N p))) ↔ TripleAt x N M := by
  refine ⟨fun h a b c => ?_, fun h => kin_kin n m h⟩
  have e := h (mul (mul (atom a) (atom b)) (atom c))
  simp only [kin_mul, kin_add, kin_lit, kin_atom, gamma_mul_left, gamma_add_left,
    gamma_atom_atom, gamma_atom_lit, gamma_lit_left, ev_add, ev_mul, ev_atom, ev_lit] at e
  rw [n (M a b) c, n (M a c) b, m (N a b) c, m (N a c) b] at e
  linear_combination e / 4

/-- Pointwise symmetry of both atomic pairings and the cyclic equality
alone do not suffice. M has a hidden antisymmetric second coordinate which
N can observe in the next contraction. -/
theorem pointwise_not_enough :
    ∃ (x : ℝ × ℝ → ℝ) (N M : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ),
      SymAt x N ∧ SymAt x M ∧ CyclicAt x N M ∧
      ∃ p, ev x (kin N (kin M p)) ≠ ev x (kin M (kin N p)) := by
  let N := fun a b : ℝ × ℝ => (a.1 * b.2 + b.1 * a.2, (0 : ℝ))
  let M := fun a b : ℝ × ℝ => ((0 : ℝ), a.1 * b.2 - b.1 * a.2)
  have n : SymAt Prod.fst N := fun _ _ => add_comm _ _
  have m : SymAt Prod.fst M := fun _ _ => rfl
  refine ⟨Prod.fst, N, M, n, m, ?_, ?_⟩
  · intro a b c
    dsimp [N, M]
    ring
  · by_contra! e
    have bad := (kin_kin_iff n m).mp e (1, 0) (1, 0) (0, 1)
    norm_num [N, M] at bad

#print axioms CyclicAt.triple
#print axioms obstruction_zero
#print axioms mismatch_mul
#print axioms mismatch_right
#print axioms correction_symm
#print axioms kin_kin
#print axioms kin_kin_cyclic
#print axioms kin_kin_iff
#print axioms pointwise_not_enough
end Wheeler.Poly
