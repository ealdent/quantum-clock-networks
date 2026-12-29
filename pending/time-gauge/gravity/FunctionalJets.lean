import MultiLocal
import ContactTrace
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# First and second variations of functions of local integrals

A configuration q has curves for arbitrary initial velocities. No norm on
the space of fields is needed. We test variations by actual derivatives
against *fixed* fields. The Hessian is a map from velocities to momenta.
-/
noncomputable section
namespace Wheeler
open Poly
variable {Q L V P : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]

structure Calculus (Q L V P : Type) [AddCommGroup V] [Module ℝ V]
    [AddCommGroup P] [Module ℝ P] where
  pair : P →ₗ[ℝ] V →ₗ[ℝ] ℝ
  separates : ∀ p, (∀ v, pair p v = 0) → p = 0
  vary : Q → V → ℝ → Q
  start : ∀ q v, vary q v 0 = q
  value : Q → L → ℝ
  momentum : Q → L → P
  hessian : Q → L → V →ₗ[ℝ] P
  dval : ∀ q v a, HasDerivAt (fun t => value (vary q v t) a) (pair (momentum q a) v) 0
  dmom : ∀ q v a w, HasDerivAt (fun t => pair (momentum (vary q v t) a) w)
    (pair (hessian q a v) w) 0
  symm : ∀ q a v w, pair (hessian q a v) w = pair (hessian q a w) v

namespace Calculus
variable (C : Calculus Q L V P)

def val (q : Q) (F : Poly L) := ev (C.value q) F

def grad (q : Q) : Poly L → P
  | lit _ => 0
  | atom a => C.momentum q a
  | add F G => grad q F + grad q G
  | mul F G => C.val q G • grad q F + C.val q F • grad q G

/-- The term where two variations land on a single local factor. -/
def diagonal (q : Q) : Poly L → (V →ₗ[ℝ] P)
  | lit _ => 0
  | atom a => C.hessian q a
  | add F G => diagonal q F + diagonal q G
  | mul F G => C.val q G • diagonal q F + C.val q F • diagonal q G

/-- The term where two variations land on separate local factors. -/
def mixed (q : Q) : Poly L → (V →ₗ[ℝ] P)
  | lit _ | atom _ => 0
  | add F G => mixed q F + mixed q G
  | mul F G =>
    (C.val q G • mixed q F + C.val q F • mixed q G) +
      ((C.pair (C.grad q F)).smulRight (C.grad q G) +
       (C.pair (C.grad q G)).smulRight (C.grad q F))

theorem first (q : Q) (v : V) (F : Poly L) :
    HasDerivAt (fun t => C.val (C.vary q v t) F) (C.pair (C.grad q F) v) 0 := by
  induction F with
  | lit r => simpa [val, grad] using hasDerivAt_const (0 : ℝ) r
  | atom a => exact C.dval q v a
  | add F G ih ig => simpa [val, grad] using HasDerivAt.add ih ig
  | mul F G ih ig =>
    simpa only [val, ev_mul, grad, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, C.start, mul_comm] using ih.mul ig


def secondMap (q : Q) (F : Poly L) := C.diagonal q F + C.mixed q F

theorem second (q : Q) (v w : V) (F : Poly L) :
    HasDerivAt (fun t => C.pair (C.grad (C.vary q v t) F) w)
      (C.pair (C.secondMap q F v) w) 0 := by
  induction F with
  | lit r => simpa [grad, secondMap, mixed, diagonal] using hasDerivAt_const (0:ℝ) (0:ℝ)
  | atom a => simpa [grad, secondMap, mixed, diagonal] using C.dmom q v a w
  | add F G ih ig =>
    convert HasDerivAt.add ih ig using 1
    · funext r; simp [grad]
    · simp only [secondMap, diagonal, mixed, map_add, LinearMap.add_apply]
      ring
  | mul F G ih ig =>
    have h := HasDerivAt.add ((C.first q v G).mul ih) ((C.first q v F).mul ig)
    convert h using 1
    · funext r; simp [grad]
    · simp only [C.start, secondMap, diagonal, mixed, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smulRight_apply, smul_eq_mul]
      ring

theorem separate {x y : P} (h : ∀ v, C.pair x v = C.pair y v) : x = y := by
  apply sub_eq_zero.mp
  exact C.separates _ fun v => by rw [map_sub, LinearMap.sub_apply, h v, sub_self]

theorem grad_eq {F G : Poly L} (he : ∀ q, C.val q F = C.val q G) (q : Q) :
    C.grad q F = C.grad q G := by
  apply C.separate
  intro v
  have h := C.first q v F
  simp_rw [he] at h
  exact h.unique (C.first q v G)

theorem second_eq {F G : Poly L} (he : ∀ q, C.val q F = C.val q G) (q : Q) :
    C.secondMap q F = C.secondMap q G := by
  apply LinearMap.ext
  intro v
  apply C.separate
  intro w
  have h := C.second q v w F
  simp_rw [C.grad_eq he] at h
  exact h.unique (C.second q v w G)


theorem delta_value (q : Q) (u : L → L) (v : V)
    (hu : ∀ a, C.value q (u a) = C.pair (C.momentum q a) v) (F : Poly L) :
    ev (C.value q) (delta u F) = C.pair (C.grad q F) v := by
  induction F with
  | lit => simp [grad]
  | atom a => exact hu a
  | add F G ih ij => simp [grad, ih, ij]
  | mul F G ih ij => simp [grad, ih, ij, val]; ring

structure SymbolAt (q : Q) (N : L → L → L) (A : P →ₗ[ℝ] V) : Prop where
  symm : ∀ p r, C.pair p (A r) = C.pair r (A p)
  on_atom : ∀ a b, C.value q (N a b) = C.pair (C.momentum q a) (A (C.momentum q b))

variable {C} {q : Q} {N : L → L → L} {A : P →ₗ[ℝ] V}

theorem SymbolAt.gamma_value (g : C.SymbolAt q N A) (F G : Poly L) :
    ev (C.value q) (gamma N F G) = C.pair (C.grad q F) (A (C.grad q G)) := by
  induction F with
  | lit => simp [grad]
  | atom a =>
    rw [gamma_atom_left, grad, g.symm]
    exact C.delta_value q (N a) (A (C.momentum q a))
      (fun b => (g.on_atom a b).trans (g.symm _ _)) G
  | add F E h j => simp [grad, h, j]
  | mul F E h j => simp [grad, h, j, val]; ring

theorem SymbolAt.kin_trace (g : C.SymbolAt q N A) (F : Poly L) :
    TraceAt A (C.mixed q F) (ev (C.value q) (kin N F)) := by
  induction F with
  | lit | atom => exact TraceAt.zero A
  | add F G h j => exact h.add j
  | mul F G h j =>
    rw [mixed, ev_kin_mul, g.gamma_value]
    have h0 := ((h.smul (C.val q G)).add (j.smul (C.val q F))).add
      ((TraceAt.one A (C.pair (C.grad q F)) (C.grad q G)).add
       (TraceAt.one A (C.pair (C.grad q G)) (C.grad q F)))
    convert h0 using 1
    rw [g.symm (C.grad q G)]
    unfold val
    ring

#print axioms first
#print axioms second
#print axioms second_eq
#print axioms SymbolAt.kin_trace
end Calculus
end Wheeler
