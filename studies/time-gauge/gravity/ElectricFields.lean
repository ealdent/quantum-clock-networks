import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Geometry used by the density-two U(1)³ model. A chart needs only
commuting partial derivatives on a real algebra of functions. The electric
fields are vector densities of weight one. The Abelian Gauss constraint is
implemented by taking their divergence-free subspace. -/
noncomputable section
namespace Electric
open Finset

structure Chart (I R : Type) [CommRing R] [Algebra ℝ R] where
  d : I → Derivation ℝ R R
  commute : ∀ i j f, d i (d j f) = d j (d i f)

variable {I R : Type} [Fintype I] [CommRing R] [Algebra ℝ R]
namespace Chart
variable (C : Chart I R) (X Y Z : I → R) (f g : R)

/-- Differentiation of a scalar in a given direction. -/
def dir (X : I → R) (f : R) : R := ∑ i, X i * C.d i f

def div (X : I → R) : R := ∑ i, C.d i (X i)

/-- Coordinate expression of the Lie bracket. -/
def br (X Y : I → R) : I → R := fun i => C.dir X (Y i) - C.dir Y (X i)

theorem dir_add : C.dir X (f + g) = C.dir X f + C.dir X g := by
  simp only [dir, map_add, mul_add, sum_add_distrib]

theorem dir_sub : C.dir X (f - g) = C.dir X f - C.dir X g := by
  simp only [dir, map_sub, mul_sub, sum_sub_distrib]

theorem dir_mul : C.dir X (f * g) = f * C.dir X g + g * C.dir X f := by
  simp only [dir, Derivation.leibniz, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem add_dir : C.dir (X + Y) f = C.dir X f + C.dir Y f := by
  simp only [dir, Pi.add_apply, add_mul, sum_add_distrib]

theorem sub_dir : C.dir (X - Y) f = C.dir X f - C.dir Y f := by
  simp only [dir, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem scale_dir : C.dir (f • X) g = f * C.dir X g := by
  simp only [dir, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

theorem div_add : C.div (X + Y) = C.div X + C.div Y := by
  simp only [div, Pi.add_apply, map_add, sum_add_distrib]

theorem div_mul : C.div (f • X) = f * C.div X + C.dir X f := by
  simp only [div, dir, Pi.smul_apply, Derivation.leibniz, smul_eq_mul, sum_add_distrib, mul_sum]

theorem br_add : C.br (X + Y) Z = C.br X Z + C.br Y Z := by
  ext i
  simp only [br, Pi.add_apply, add_dir, dir_add]
  abel

theorem br_sub : C.br X (Y - Z) = C.br X Y - C.br X Z := by
  ext i
  simp only [br, Pi.sub_apply, sub_dir, dir_sub]
  abel

theorem br_skew : C.br X Y = -C.br Y X := by
  ext i
  simp [br]

theorem br_mul : C.br X (f • Y) = f • C.br X Y + C.dir X f • Y := by
  ext i
  simp only [br, Pi.smul_apply, smul_eq_mul, Pi.add_apply, dir_mul, scale_dir]
  ring

theorem mul_br : C.br (f • X) Y = f • C.br X Y - C.dir Y f • X := by
  rw [C.br_skew, C.br_mul, C.br_skew Y X]
  simp [sub_eq_add_neg, add_comm]

/-- Both terms differentiating the scalar twice cancel. -/
theorem br_dir : C.dir (C.br X Y) f = C.dir X (C.dir Y f) - C.dir Y (C.dir X f) := by
  simp only [br, dir, map_sum, Derivation.leibniz, smul_eq_mul, mul_add, sum_add_distrib,
    sub_mul, sum_sub_distrib, sum_mul, mul_sum]
  have flip (A B : I → R) :
      (∑ i, ∑ j, A j * C.d j (B i) * C.d i f) =
        ∑ j, ∑ i, A j * (C.d i f * C.d j (B i)) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring
  have second :
      (∑ i, ∑ j, X i * (Y j * C.d i (C.d j f))) =
        ∑ j, ∑ i, Y j * (X i * C.d j (C.d i f)) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [C.commute i j]
    ring
  rw [flip X Y, flip Y X, second]
  abel

theorem div_br : C.div (C.br X Y) = C.dir X (C.div Y) - C.dir Y (C.div X) := by
  simp only [div, br, dir, map_sub, map_sum, Derivation.leibniz, smul_eq_mul,
    sum_add_distrib, sum_sub_distrib, mul_sum]
  have second (A B : I → R) :
      (∑ i, ∑ j, A j * C.d i (C.d j (B i))) = ∑ j, ∑ i, A j * C.d j (C.d i (B i)) := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [C.commute i j]
  have first : (∑ i, ∑ j, C.d j (Y i) * C.d i (X j)) =
      ∑ j, ∑ i, C.d i (X j) * C.d j (Y i) := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_comm _ _
  rw [second X Y, second Y X, first]
  abel

theorem jacobi : C.br X (C.br Y Z) - C.br Y (C.br X Z) = C.br (C.br X Y) Z := by
  ext i
  simp only [br, Pi.sub_apply, dir_sub, br_dir]
  abel

/-- Lie derivative for vector *densities*. The divergence term fixes the
weight. Dropping it would make the Gauss condition unstable. -/
def drag (X Y : I → R) := C.br X Y + C.div X • Y

theorem div_drag : C.div (C.drag X Y) = C.dir X (C.div Y) + C.div X * C.div Y := by
  rw [drag, div_add, div_br, div_mul]
  abel

theorem drag_add : C.drag X (Y + Z) = C.drag X Y + C.drag X Z := by
  unfold drag
  rw [C.br_skew X (Y + Z), br_add, C.br_skew Y X, C.br_skew Z X, smul_add]
  abel

theorem add_drag : C.drag (X + Y) Z = C.drag X Z + C.drag Y Z := by
  simp only [drag, br_add, div_add, add_smul]
  abel

theorem sub_drag : C.drag (X - Y) Z = C.drag X Z - C.drag Y Z := by
  rw [eq_sub_iff_add_eq, ← add_drag, sub_add_cancel]

theorem drag_mul : C.drag X (f • Y) = f • C.drag X Y + C.dir X f • Y := by
  unfold drag
  rw [C.br_mul, smul_add, smul_comm (C.div X) f]
  abel

theorem drag_br : C.drag X (C.drag Y Z) - C.drag Y (C.drag X Z) =
    C.drag (C.br X Y) Z := by
  have e (A B : I → R) : C.drag A (C.drag B Z) =
      C.drag A (C.br B Z) + (C.div B • C.drag A Z + C.dir A (C.div B) • Z) := by
    rw [show C.drag B Z = C.br B Z + C.div B • Z from rfl, drag_add, drag_mul]
  rw [e X Y, e Y X]
  simp only [drag, div_br, ← jacobi, sub_smul, smul_add, smul_comm (C.div X) (C.div Y)]
  abel

theorem drag_smul (r : ℝ) : C.drag X (r • Y) = r • C.drag X Y := by
  ext i
  simp only [drag, br, dir, Pi.smul_apply, Pi.add_apply, Derivation.map_smul, smul_eq_mul,
    mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, smul_add, smul_sub]

theorem smul_drag (r : ℝ) : C.drag (r • X) Y = r • C.drag X Y := by
  ext i
  simp only [drag, br, dir, div, Pi.smul_apply, Pi.add_apply, Derivation.map_smul, smul_eq_mul,
    mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, smul_add, smul_sub]

/-- Configuration variables after solving Gauss. -/
def solenoidal : Submodule ℝ (I → R) where
  carrier := {X | C.div X = 0}
  zero_mem' := by simp [div]
  add_mem' := by
    intro A B ha hb
    change C.div A = 0 at ha
    change C.div B = 0 at hb
    change C.div (A + B) = 0
    rw [div_add, ha, hb, add_zero]
  smul_mem' := by
    intro r A ha
    change C.div A = 0 at ha
    change C.div (r • A) = 0
    rw [show C.div (r • A) = r • C.div A by
      simp only [div, Pi.smul_apply, Derivation.map_smul, Finset.smul_sum], ha, smul_zero]

abbrev Flux := ↥C.solenoidal

theorem gauss (E : C.Flux) : C.div E.val = 0 := E.property

def move : (I → R) →ₗ[ℝ] C.Flux →ₗ[ℝ] C.Flux :=
  LinearMap.mk₂ ℝ
    (fun A E => ⟨C.drag A E.val, by
      change C.div (C.drag A E.val) = 0
      rw [div_drag, gauss]
      simp [dir]⟩)
    (fun A B E => Subtype.ext (C.add_drag A B E.val))
    (fun r A E => Subtype.ext (C.smul_drag A E.val r))
    (fun A E F => Subtype.ext (C.drag_add A E.val F.val))
    (fun r A E => Subtype.ext (C.drag_smul A E.val r))

theorem move_move (E : C.Flux) :
    C.move X (C.move Y E) - C.move Y (C.move X E) = C.move (C.br X Y) E :=
  Subtype.ext (C.drag_br X Y E.val)

/-- One cyclic component of the normal deformation. On Gauss fields it
is just the Lie derivative along an electric shift. -/
def twist (f : R) : C.Flux →ₗ[ℝ] C.Flux →ₗ[ℝ] C.Flux :=
  C.move.comp (f • C.solenoidal.subtype)

theorem twist_eq (E F : C.Flux) : C.twist f E F = C.move (f • E.val) F := rfl

theorem twist_apply (E F : C.Flux) :
    (C.twist f E F).val = f • C.br E.val F.val + C.dir E.val f • F.val -
      C.dir F.val f • E.val := by
  change C.drag (f • E.val) F.val = _
  rw [drag, mul_br, div_mul, gauss, mul_zero, zero_add]
  abel

/-- The variation of the Abelian curvature term is the divergence of
the antisymmetric product. This identifies the field used below without
postulating a constraint bracket. -/
theorem curl (E F : C.Flux) (a : I) :
    (C.twist f E F).val a =
      ∑ b, C.d b (f * (E.val b * F.val a - F.val b * E.val a)) := by
  have prod (U V : C.Flux) :
      (∑ b, C.d b (f * (U.val b * V.val a))) =
        f * C.dir U.val (V.val a) + C.dir U.val f * V.val a := by
    have decomp (b : I) :
        C.d b (f * (U.val b * V.val a)) =
          f * (U.val b * C.d b (V.val a)) + (U.val b * C.d b f) * V.val a +
          f * V.val a * C.d b (U.val b) := by
      simp only [Derivation.leibniz, smul_eq_mul]
      ring
    simp only [decomp, sum_add_distrib, ← mul_sum, ← sum_mul]
    change f * C.dir U.val (V.val a) + C.dir U.val f * V.val a +
      f * V.val a * C.div U.val = _
    rw [gauss, mul_zero, add_zero]
  simp only [mul_sub, map_sub, sum_sub_distrib, prod, twist_apply, br, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem twist_skew (E F : C.Flux) : C.twist f E F = -C.twist f F E := by
  apply Subtype.ext
  change (C.twist f E F).val = -(C.twist f F E).val
  rw [twist_apply, twist_apply, C.br_skew E.val F.val, smul_neg]
  abel

theorem twist_self (E : C.Flux) : C.twist f E E = 0 := by
  apply Subtype.ext
  funext a
  rw [curl]
  simp

/-- A density-two constraint takes lapses of weight minus one. -/
def lapse (X : I → R) (f : R) := C.dir X f - f * C.div X

theorem move_twist (E F : C.Flux) :
    C.move X (C.twist f E F) - (C.twist f (C.move X E) F + C.twist f E (C.move X F)) =
      C.twist (C.lapse X f) E F := by
  rw [twist_eq, twist_eq, twist_eq, twist_eq, add_comm, ← sub_sub, move_move,
    ← LinearMap.sub_apply]
  have h : C.br X (f • E.val) - f • (C.move X E).val = C.lapse X f • E.val := by
    change C.br X (f • E.val) - f • C.drag X E.val = _
    rw [br_mul, drag, smul_add, lapse, sub_smul, mul_smul]
    abel
  rw [← h, map_sub]

/-- One electric field's contribution to the shift produced by two
normal deformations. Swapping f and g switches signature conventions. -/
def piece (f g : R) (E : C.Flux) := (g * C.dir E.val f - f * C.dir E.val g) • E.val

theorem piece_eq (E : C.Flux) :
    C.piece f g E = C.br (g • E.val) (f • E.val) := by
  rw [mul_br, br_mul, scale_dir, show C.br E.val E.val = 0 by ext; simp [br]]
  simp only [piece, smul_zero, zero_add, smul_smul, sub_smul]

theorem piece_self (E : C.Flux) : C.move (C.piece f g E) E = 0 :=
  C.twist_self _ E

/-- Skewness and the Lie derivative identity suffice for the hard bracket. -/
theorem twist_twist (E F : C.Flux) :
    C.twist f (C.twist g E F) E - C.twist g (C.twist f E F) E =
      C.move (C.piece f g E) F := by
  rw [twist_skew, C.twist_skew g (C.twist f E F) E, neg_sub_neg, piece_eq, ← move_move]
  rfl

#print axioms br_dir
#print axioms div_br
#print axioms move_move
#print axioms curl
#print axioms move_twist
#print axioms twist_twist

end Chart
end Electric
