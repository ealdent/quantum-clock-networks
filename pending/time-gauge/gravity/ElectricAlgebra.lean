import ElectricFields
import PolynomialTests

/-! Exact local commutators of the Euclidean U(1)³ constraints on complex
polynomial functionals of three divergence-free electric fields. The
Hamiltonian is of density weight two, so the lapse has weight minus one.
The equations hold off the Hamiltonian and spatial constraint surface.
There is no inner product on the test space in this calculation. -/
noncomputable section
open FieldTest

namespace FieldTest.Expr
variable {X V W : Type} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def pair (a : Expr X V) (b : Expr X W) : Expr X (V × W) :=
  .add (.lin (LinearMap.inl ℝ V W) a) (.lin (LinearMap.inr ℝ V W) b)

@[simp] theorem pair_ev (a : Expr X V) (b : Expr X W) (x : X) :
    (pair a b).ev x = (a.ev x, b.ev x) := by simp [pair]

@[simp] theorem pair_along (a : Expr X V) (b : Expr X W) (P : Expr X X) :
    P.along (pair a b) = pair (P.along a) (P.along b) := rfl

end FieldTest.Expr

namespace Electric.Chart

variable {I R : Type} [Fintype I] [CommRing R] [Algebra ℝ R] (C : Chart I R)

abbrev Triad := C.Flux × C.Flux × C.Flux
abbrev Gen := Expr C.Triad C.Triad

def x : Expr C.Triad C.Flux := .lin (LinearMap.fst ℝ _ _) .var
def y : Expr C.Triad C.Flux := .lin (LinearMap.fst ℝ _ _) (.lin (LinearMap.snd ℝ _ _) .var)
def z : Expr C.Triad C.Flux := .lin (LinearMap.snd ℝ _ _) (.lin (LinearMap.snd ℝ _ _) .var)

/-- The spatial shift acts by the Lie derivative on each electric field. -/
def spatial (X : I → R) : C.Gen :=
  .pair (.lin (C.move X) C.x)
    (.pair (.lin (C.move X) C.y) (.lin (C.move X) C.z))

/-- Normal deformation in the electric representation. Each component
is the curl in ElectricFields, in cyclic order. -/
def normal (f : R) : C.Gen :=
  .pair (.bil (C.twist f) C.y C.z)
    (.pair (.bil (C.twist f) C.z C.x) (.bil (C.twist f) C.x C.y))

/-- The structure function raised with the densitized inverse metric. -/
def shift (f g : R) (e : C.Triad) :=
  C.piece f g e.1 + C.piece f g e.2.1 + C.piece f g e.2.2

variable (X Y : I → R) (f g : R) (e : C.Triad)

theorem spatial_ev : (C.spatial X).ev e =
    (C.move X e.1, C.move X e.2.1, C.move X e.2.2) := by simp [spatial, x, y, z]

theorem normal_ev : (C.normal f).ev e =
    (C.twist f e.2.1 e.2.2, C.twist f e.2.2 e.1, C.twist f e.1 e.2.1) := by
  simp [normal, x, y, z]

theorem spatial_deriv (P : C.Gen) : (P.along (C.spatial X)).ev e =
    (C.move X (P.ev e).1, C.move X (P.ev e).2.1, C.move X (P.ev e).2.2) := by
  simp [spatial, x, y, z]

theorem normal_deriv (P : C.Gen) : (P.along (C.normal f)).ev e =
    (C.twist f (P.ev e).2.1 e.2.2 + C.twist f e.2.1 (P.ev e).2.2,
      C.twist f (P.ev e).2.2 e.1 + C.twist f e.2.2 (P.ev e).1,
      C.twist f (P.ev e).1 e.2.1 + C.twist f e.1 (P.ev e).2.1) := by
  simp [normal, x, y, z]

theorem DD : (C.spatial (C.br X Y)).ev e =
    ((C.spatial Y).along (C.spatial X)).ev e - ((C.spatial X).along (C.spatial Y)).ev e := by
  simp only [spatial_deriv, spatial_ev, Prod.mk_sub_mk, move_move]

theorem DH : (C.normal (C.lapse X f)).ev e =
    ((C.normal f).along (C.spatial X)).ev e - ((C.spatial X).along (C.normal f)).ev e := by
  simp only [spatial_deriv, normal_deriv, spatial_ev, normal_ev, Prod.mk_sub_mk, move_twist]

theorem component (A B D : C.Flux) :
    (C.twist f (C.twist g D A) D + C.twist f B (C.twist g A B)) -
      (C.twist g (C.twist f D A) D + C.twist g B (C.twist f A B)) =
      C.move (C.piece f g D) A + C.move (C.piece f g B) A := by
  have rot (s t : R) : C.twist s B (C.twist t A B) = C.twist s (C.twist t B A) B := by
    rw [C.twist_skew s B, C.twist_skew t A B, map_neg, LinearMap.neg_apply, neg_neg]
  rw [rot f g, rot g f, add_sub_add_comm, twist_twist, twist_twist]

theorem HH : (C.spatial (C.shift f g e)).ev e =
    ((C.normal g).along (C.normal f)).ev e - ((C.normal f).along (C.normal g)).ev e := by
  simp only [normal_deriv, normal_ev, spatial_ev, shift, map_add, LinearMap.add_apply,
    Prod.mk_sub_mk, component, piece_self, zero_add, add_zero]
  simp only [Prod.mk.injEq]
  exact ⟨add_comm _ _, trivial, add_comm _ _⟩

/-- All three quantum constraints on the same domain, with their factors
of i. The shift in the third equation is computed on the actual field
at which the two derivatives have been evaluated. -/
theorem algebra (p : Wave C.Triad) :
    ((momentum (C.spatial X) (momentum (C.spatial Y) p)).val e -
      (momentum (C.spatial Y) (momentum (C.spatial X) p)).val e =
        Complex.I * (momentum (C.spatial (C.br X Y)) p).val e) ∧
    ((momentum (C.spatial X) (momentum (C.normal f) p)).val e -
      (momentum (C.normal f) (momentum (C.spatial X) p)).val e =
        Complex.I * (momentum (C.normal (C.lapse X f)) p).val e) ∧
    ((momentum (C.normal f) (momentum (C.normal g) p)).val e -
      (momentum (C.normal g) (momentum (C.normal f) p)).val e =
        Complex.I * (momentum (C.spatial (C.shift f g e)) p).val e) :=
  ⟨quantum _ _ _ e (C.DD X Y e) p, quantum _ _ _ e (C.DH X f e) p,
    quantum _ _ _ e (C.HH f g e) p⟩

/-- Components of Q^{ab}=Σᵢ Eᵃᵢ Eᵇᵢ. No division by the determinant. -/
def metric (e : C.Triad) (a b : I) :=
  e.1.val a * e.1.val b + e.2.1.val a * e.2.1.val b + e.2.2.val a * e.2.2.val b

theorem structure_function (a : I) : C.shift f g e a =
    ∑ b, C.metric e a b * (g * C.d b f - f * C.d b g) := by
  simp only [shift, piece, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dir, metric,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring

#print axioms DD
#print axioms DH
#print axioms HH
#print axioms algebra
#print axioms structure_function

end Electric.Chart
