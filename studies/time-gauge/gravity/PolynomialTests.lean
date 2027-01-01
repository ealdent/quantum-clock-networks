import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Module

/-! A common algebraic domain for first-order constraints on fields.

The field space X need not carry a norm. Build polynomial functionals from
arbitrary real linear and bilinear maps. Differentiate along a straight
line in the field space. This gives an actual derivative of functions,
independent of which expression represented them. No topology on the
infinite-dimensional space, infinite-dimensional measure or choice of a
self-adjoint extension is used.
-/
noncomputable section
namespace FieldTest

variable {X U V W : Type} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- A curve which is a finite sum of differentiable scalar curves times
fixed vectors. Only its derivative at zero is required. -/
inductive Plot (V : Type) [AddCommGroup V] [Module ℝ V] : (ℝ → V) → V → Prop where
  | simple {s : ℝ → ℝ} {d : ℝ} (h : HasDerivAt s d 0) (v : V) :
      Plot V (fun t => s t • v) (d • v)
  | add {f g : ℝ → V} {u v : V} (hf : Plot V f u) (hg : Plot V g v) :
      Plot V (fun t => f t + g t) (u + v)

variable {f : ℝ → U} {u : U} {g : ℝ → V} {v : V}

theorem Plot.const (x : V) : Plot V (fun _ => x) 0 := by
  simpa using Plot.simple (hasDerivAt_const (0 : ℝ) (1 : ℝ)) x

theorem Plot.linear (hf : Plot U f u) (A : U →ₗ[ℝ] V) :
    Plot V (fun t => A (f t)) (A u) := by
  induction hf with
  | simple h x => simpa only [map_smul] using Plot.simple h (A x)
  | add _ _ ih ik => simpa only [map_add] using ih.add ik

theorem Plot.product (hf : Plot U f u) (hg : Plot V g v) (B : U →ₗ[ℝ] V →ₗ[ℝ] W) :
    Plot W (fun t => B (f t) (g t)) (B u (g 0) + B (f 0) v) := by
  induction hf with
  | simple hs x =>
    induction hg with
    | simple ht y =>
      simpa only [map_smul, LinearMap.smul_apply, smul_smul, add_smul, Pi.mul_apply, mul_comm]
        using Plot.simple (hs.mul ht) (B x y)
    | add _ _ ih ik =>
      simp only [map_add]
      rw [add_add_add_comm]
      exact ih.add ik
  | add _ _ ih ik =>
    simp only [map_add, LinearMap.add_apply]
    rw [add_add_add_comm]
    exact ih.add ik

theorem Plot.derivative {F : ℝ → ℂ} {w : ℂ} (h : Plot ℂ F w) :
    HasDerivAt F w 0 := by
  induction h with
  | simple p x => simpa using p.smul_const x
  | add _ _ ih ik => exact ih.add ik

/-- Syntax for a polynomial in a field. Types of intermediate results may
be spaces of fields, even when the final result is a complex number. -/
inductive Expr (X : Type) [AddCommGroup X] [Module ℝ X] :
    (V : Type) → [AddCommGroup V] → [Module ℝ V] → Type 1 where
  | var : Expr X X
  | const {V : Type} [AddCommGroup V] [Module ℝ V] (v : V) : Expr X V
  | add {V : Type} [AddCommGroup V] [Module ℝ V] (a b : Expr X V) : Expr X V
  | lin {U V : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
      (A : U →ₗ[ℝ] V) (a : Expr X U) : Expr X V
  | bil {U V W : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
      [AddCommGroup W] [Module ℝ W] (B : U →ₗ[ℝ] V →ₗ[ℝ] W) (a : Expr X U) (b : Expr X V) :
      Expr X W

namespace Expr

def ev : Expr X V → X → V :=
  Expr.rec (motive := fun V _ _ _ => X → V)
    (fun x => x)
    (fun v _ => v)
    (fun _ _ a b x => a x + b x)
    (fun A _ a x => A (a x))
    (fun B _ _ a b x => B (a x) (b x))

/-- Directional derivative, still in the common domain. -/
def along (P : Expr X X) : Expr X V → Expr X V :=
  Expr.rec (motive := fun V _ _ _ => Expr X V)
    P (fun _ => .const 0)
    (fun _ _ a b => .add a b)
    (fun A _ a => .lin A a)
    (fun B a b da db => .add (.bil B da b) (.bil B a db))

@[simp] theorem ev_var (x : X) : (var : Expr X X).ev x = x := rfl
@[simp] theorem ev_const (v : V) (x : X) : (const v).ev x = v := rfl
@[simp] theorem ev_add (a b : Expr X V) (x : X) : (add a b).ev x = a.ev x + b.ev x := rfl
@[simp] theorem ev_lin (A : U →ₗ[ℝ] V) (a : Expr X U) (x : X) :
    (lin A a).ev x = A (a.ev x) := rfl
@[simp] theorem ev_bil (B : U →ₗ[ℝ] V →ₗ[ℝ] W) (a : Expr X U) (b : Expr X V) (x : X) :
    (bil B a b).ev x = B (a.ev x) (b.ev x) := rfl
@[simp] theorem along_var (P : Expr X X) : along P var = P := rfl
@[simp] theorem along_const (P : Expr X X) (v : V) : along P (const v) = const 0 := rfl
@[simp] theorem along_add (P : Expr X X) (a b : Expr X V) :
    along P (add a b) = add (along P a) (along P b) := rfl
@[simp] theorem along_lin (P : Expr X X) (A : U →ₗ[ℝ] V) (a : Expr X U) :
    along P (lin A a) = lin A (along P a) := rfl
@[simp] theorem along_bil (P : Expr X X) (B : U →ₗ[ℝ] V →ₗ[ℝ] W) (a : Expr X U) (b : Expr X V) :
    along P (bil B a b) = add (bil B (along P a) b) (bil B a (along P b)) := rfl

theorem line (P : Expr X X) (a : Expr X V) (x : X) :
    Plot V (fun t : ℝ => a.ev (x + t • P.ev x)) ((along P a).ev x) := by
  induction a with
  | var => simpa only [ev_var, along_var, id_eq, zero_add, one_smul] using
      (Plot.const x).add (Plot.simple (hasDerivAt_id (0 : ℝ)) (P.ev x))
  | const v => exact Plot.const v
  | add _ _ ih ik => exact ih.add ik
  | lin A _ ih => exact ih.linear A
  | bil B _ _ ih ik =>
    simpa only [ev_bil, ev_add, along_bil, zero_smul, add_zero] using ih.product ik B

theorem comm (P Q R : Expr X X) (x : X)
    (h : R.ev x = (along P Q).ev x - (along Q P).ev x) (a : Expr X V) :
    (along P (along Q a)).ev x - (along Q (along P a)).ev x = (along R a).ev x := by
  induction a with
  | var => exact h.symm
  | const v => simp
  | add _ _ ih ik => simp only [along_add, ev_add, ← ih, ← ik]; abel
  | lin A _ ih => simp only [along_lin, ev_lin, ← ih, map_sub]
  | bil B _ _ ih ik =>
    simp only [along_bil, ev_bil, along_add, ev_add, ← ih, ← ik, map_sub, LinearMap.sub_apply]
    abel

end Expr

/-- A *function* on the field space. Expressions that agree on fields are
already identified, before any operator acts. -/
def tests (X : Type) [AddCommGroup X] [Module ℝ X] : Submodule ℂ (X → ℂ) where
  carrier := {p | ∃ a : Expr X ℂ, a.ev = p}
  zero_mem' := ⟨.const 0, rfl⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨.add a b, rfl⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    exact ⟨.lin (c • LinearMap.id) a, rfl⟩

abbrev Wave (X : Type) [AddCommGroup X] [Module ℝ X] := ↥(tests X)

def test (a : Expr X ℂ) : Wave X := ⟨a.ev, a, rfl⟩

theorem has_direction (P : Expr X X) (p : Wave X) (x : X) :
    DifferentiableAt ℝ (fun t : ℝ => p.val (x + t • P.ev x)) 0 := by
  obtain ⟨a, e⟩ := p.property
  rw [← e]
  exact (Expr.line P a x).derivative.differentiableAt

/-- Lie derivative on polynomial wave functionals. -/
def act (P : Expr X X) : Module.End ℂ (Wave X) where
  toFun p := ⟨fun x => deriv (fun t : ℝ => p.val (x + t • P.ev x)) 0, by
    obtain ⟨a, e⟩ := p.property
    exact ⟨P.along a, funext fun x => by rw [← e]; exact (Expr.line P a x).derivative.deriv.symm⟩⟩
  map_add' p q := by
    apply Subtype.ext
    exact funext fun x => ((has_direction P p x).hasDerivAt.add
      (has_direction P q x).hasDerivAt).deriv
  map_smul' c p := by
    apply Subtype.ext
    exact funext fun x => ((has_direction P p x).hasDerivAt.const_smul c).deriv

@[simp] theorem act_test (P : Expr X X) (a : Expr X ℂ) (x : X) :
    (act P (test a)).val x = (P.along a).ev x :=
  (Expr.line P a x).derivative.deriv

theorem act_of_test (P : Expr X X) (a : Expr X ℂ) :
    act P (test a) = test (P.along a) := Subtype.ext (funext (act_test P a))

theorem act_at (P Q : Expr X X) (x : X) (h : P.ev x = Q.ev x) (p : Wave X) :
    (act P p).val x = (act Q p).val x := by
  change deriv (fun t : ℝ => p.val (x + t • P.ev x)) 0 =
    deriv (fun t : ℝ => p.val (x + t • Q.ev x)) 0
  rw [h]

/-- Pointwise evaluation permits a field-dependent smearing on the right.
The derivatives on the left act on *all* coefficients of both constraints. -/
theorem commutator (P Q R : Expr X X) (x : X)
    (h : R.ev x = (P.along Q).ev x - (Q.along P).ev x) (p : Wave X) :
    (act P (act Q p)).val x - (act Q (act P p)).val x = (act R p).val x := by
  obtain ⟨a, e⟩ := p.property
  rw [show p = test a from Subtype.ext e.symm, act_of_test Q a, act_of_test P a,
    act_test, act_test, act_test]
  exact Expr.comm P Q R x h a

/-- The momentum convention is -i times directional differentiation, with ℏ = 1. -/
def momentum (P : Expr X X) : Module.End ℂ (Wave X) := -Complex.I • act P

theorem quantum (P Q R : Expr X X) (x : X)
    (h : R.ev x = (Q.along P).ev x - (P.along Q).ev x) (p : Wave X) :
    (momentum P (momentum Q p)).val x - (momentum Q (momentum P p)).val x =
      Complex.I * (momentum R p).val x := by
  simp only [momentum, LinearMap.smul_apply, map_smul, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul]
  rw [← commutator Q P R x h p]
  ring

/-- Equality of actions on linear tests already detects the vector field. -/
theorem detected (P : Expr X X) (x : X) :
    (∀ p : Wave X, (act P p).val x = 0) ↔ P.ev x = 0 := by
  constructor
  · intro h
    apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
    intro ℓ
    have z := h (test (.lin (Complex.ofRealCLM.toLinearMap.comp ℓ) .var))
    rw [act_test, Expr.along_lin, Expr.along_var, Expr.ev_lin, LinearMap.comp_apply] at z
    exact Complex.ofReal_eq_zero.mp z
  · intro h p
    change deriv (fun t : ℝ => p.val (x + t • P.ev x)) 0 = 0
    simp [h]

#print axioms Expr.line
#print axioms commutator
#print axioms quantum
#print axioms detected
end FieldTest
