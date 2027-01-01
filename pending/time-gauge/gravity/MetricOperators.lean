import MetricDomain
import LocalHamiltonian

/-!
# Normal and tangential operators on the common metric domain

The data below specify the local atoms and their first variations. No
bracket relation is part of either record. The kinetic term acts on the
mixed second variation, using the locality condition for its descent
from polynomials to complex functions.
-/

noncomputable section

namespace Wheeler.Calculus

variable {Q L V P : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]

/-- Local potential, contraction, symbol and change of the symbol.
Only the tested change of the contraction is specified. -/
structure Normal (C : Calculus Q L V P) where
  U : L
  N : L → L → L
  A : Q → P →ₗ[ℝ] V
  sym : ∀ q, C.SymbolAt q N (A q)
  dA : Q → V → P → P → ℝ
  diff : ∀ q v a b, C.pair (C.momentum q (N a b)) v =
    dA q v (C.momentum q a) (C.momentum q b) +
      C.pair (C.hessian q a v) (A q (C.momentum q b)) +
      C.pair (C.hessian q b v) (A q (C.momentum q a))

/-- A shift can itself be field-dependent. Its derivative enters whenever
another generator acts on its coefficients. -/
structure Shift (C : Calculus Q L V P) where
  S : L → L
  X : Q → V
  dX : Q → V → V
  value : ∀ q a, C.value q (S a) = C.pair (C.momentum q a) (X q)
  diff : ∀ q v a, C.pair (C.momentum q (S a)) v =
    C.pair (C.hessian q a v) (X q) + C.pair (C.momentum q a) (dX q v)

variable {C : Calculus Q L V P}

theorem Normal.preserve (n : C.Normal) (loc : C.Locality) :
    Domain.Preserves C.value (Poly.H n.N n.U) :=
  loc.preserve_H n.U (fun q => ⟨n.A q, n.sym q⟩)

theorem Shift.preserve (s : C.Shift) : Domain.Preserves C.value (Poly.delta s.S) :=
  preserve_delta (fun q => ⟨s.X q, s.value q⟩)

/-- Scalar lapse generator, with sign −K + U. -/
def H (loc : C.Locality) (n : C.Normal) : Module.End ℂ (Domain.Wave C.value) :=
  (n.preserve loc).op

/-- Shift generator, in the convention −i δ and ℏ = 1. -/
def D (s : C.Shift) : Module.End ℂ (Domain.Wave C.value) :=
  -Complex.I • s.preserve.op

theorem H_wave (loc : C.Locality) (n : C.Normal) (a b : Poly L) :
    H loc n (Domain.wave C.value a b) =
      Domain.wave C.value (Poly.H n.N n.U a) (Poly.H n.N n.U b) :=
  (n.preserve loc).op_wave _ _

theorem D_wave (s : C.Shift) (a b : Poly L) :
    D s (Domain.wave C.value a b) =
      -Complex.I • Domain.wave C.value (Poly.delta s.S a) (Poly.delta s.S b) := by
  rw [D, LinearMap.smul_apply, Domain.Preserves.op_wave]

theorem Normal.symmetric (n : C.Normal) (q : Q) : Poly.SymAt (C.value q) n.N := by
  intro a b
  rw [(n.sym q).on_atom, (n.sym q).on_atom, (n.sym q).symm]

/-- The mixed Hessian terms on a nested pair must be kept until the
three choices of the outer argument have been added. -/
theorem Normal.nested (n m : C.Normal) (q : Q) (a b c : L) :
    C.value q (n.N a (m.N b c)) =
      m.dA q (n.A q (C.momentum q a)) (C.momentum q b) (C.momentum q c) +
      C.pair (C.hessian q b (n.A q (C.momentum q a))) (m.A q (C.momentum q c)) +
      C.pair (C.hessian q c (n.A q (C.momentum q a))) (m.A q (C.momentum q b)) := by
  rw [(n.sym q).on_atom, (n.sym q).symm, m.diff]

/-- The two Hessians of the inner pair are symmetric as a sum. -/
theorem Normal.dA_symm (n : C.Normal) (q : Q) (v : V) (a b : L) :
    n.dA q v (C.momentum q a) (C.momentum q b) =
      n.dA q v (C.momentum q b) (C.momentum q a) := by
  have g := C.grad_eq (F := Poly.atom (n.N a b)) (G := Poly.atom (n.N b a))
    (fun y => n.symmetric y a b) q
  change C.momentum q (n.N a b) = C.momentum q (n.N b a) at g
  have e := congrArg (fun p => C.pair p v) g
  beta_reduce at e
  rw [n.diff, n.diff] at e
  linear_combination e

/-- The cubic test uses three choices of input for the inner symbol. -/
def Normal.cyclic (n m : C.Normal) (q : Q) (a b c : L) : ℝ :=
  n.dA q (m.A q (C.momentum q a)) (C.momentum q b) (C.momentum q c) +
  n.dA q (m.A q (C.momentum q b)) (C.momentum q c) (C.momentum q a) +
  n.dA q (m.A q (C.momentum q c)) (C.momentum q a) (C.momentum q b)

/-- The terms containing Hessians cancel between the two orders of
contraction after summing over the three choices of outer argument. -/
theorem Normal.triple_iff (n m : C.Normal) (q : Q) :
    Poly.TripleAt (C.value q) n.N m.N ↔
      ∀ a b c, n.cyclic m q a b c = m.cyclic n q a b c := by
  unfold Poly.TripleAt
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => ?_
  simp only [Normal.nested, Normal.cyclic, C.symm]
  rw [n.dA_symm q (m.A q (C.momentum q b)) a c, m.dA_symm q (n.A q (C.momentum q b)) a c]
  constructor <;> intro e <;> linear_combination -e

/-- With both transformations of the arguments included, the Hessians
drop out of the change of a symbol under a shift. -/
theorem Shift.lie_iff (s : C.Shift) (n h : C.Normal) (q : Q) :
    Poly.LieAt (C.value q) s.S n.N h.N ↔
    ∀ a b, n.dA q (s.X q) (C.momentum q a) (C.momentum q b) -
      C.pair (C.momentum q a) (s.dX q (n.A q (C.momentum q b))) -
      C.pair (C.momentum q b) (s.dX q (n.A q (C.momentum q a))) =
      -C.pair (C.momentum q a) (h.A q (C.momentum q b)) := by
  unfold Poly.LieAt
  refine forall_congr' fun a => forall_congr' fun b => ?_
  rw [s.value, n.diff, (n.sym q).on_atom, (n.sym q).on_atom,
    (n.sym q).symm (C.momentum q a) (C.momentum q (s.S b)), s.diff, s.diff,
    (h.sym q).on_atom, C.symm q a (s.X q), C.symm q b (s.X q)]
  constructor <;> intro e <;> linear_combination e

/-- The reversed real order accounts for the two factors of −i in DD. -/
theorem Shift.bracket_iff (x y z : C.Shift) (q : Q) :
    (∀ a, C.value q (y.S (x.S a)) - C.value q (x.S (y.S a)) = C.value q (z.S a)) ↔
    ∀ a, C.pair (C.momentum q a) (x.dX q (y.X q) - y.dX q (x.X q)) =
      C.pair (C.momentum q a) (z.X q) := by
  refine forall_congr' fun a => ?_
  rw [y.value, x.value, z.value, x.diff, y.diff, C.symm q a (y.X q), map_sub]
  constructor <;> intro e <;> linear_combination e

#print axioms Normal.preserve
#print axioms Shift.preserve
#print axioms H_wave
#print axioms D_wave
#print axioms Normal.dA_symm
#print axioms Normal.triple_iff
#print axioms Shift.lie_iff
#print axioms Shift.bracket_iff

end Wheeler.Calculus
