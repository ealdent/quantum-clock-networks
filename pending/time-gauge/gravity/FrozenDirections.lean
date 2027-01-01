import DistinctPoints

/-!
# Frozen derivatives of polynomials in local integrals

A frozen derivative differentiates only the polynomial in its scalar
arguments. The replacement coefficients are literal numbers in all
subsequent differentiations. The resulting operation is symmetric in
its directions after evaluation, even on the unreduced syntax.
-/

noncomputable section
namespace Wheeler
namespace Poly
variable {L : Type}

def freeze (x : L → ℝ) : Poly L → Poly L
  | lit _ => lit 0
  | atom a => lit (x a)
  | add F G => add (freeze x F) (freeze x G)
  | mul F G => add (mul (freeze x F) G) (mul F (freeze x G))

def iter : List (L → ℝ) → Poly L → Poly L
  | [], F => F
  | x :: xs, F => freeze x (iter xs F)

variable (x y z : L → ℝ) (xs ys : List (L → ℝ)) (F G : Poly L)

@[simp] theorem freeze_lit (r : ℝ) : freeze x (lit r) = lit 0 := rfl
@[simp] theorem freeze_atom (a : L) : freeze x (atom a) = lit (x a) := rfl
@[simp] theorem freeze_add : freeze x (add F G) = add (freeze x F) (freeze x G) := rfl
@[simp] theorem freeze_mul :
    freeze x (mul F G) = add (mul (freeze x F) G) (mul F (freeze x G)) := rfl

@[simp] theorem iter_nil : iter [] F = F := rfl
@[simp] theorem iter_cons : iter (x :: xs) F = freeze x (iter xs F) := rfl

theorem iter_append : iter (xs ++ ys) F = iter xs (iter ys F) := by
  induction xs <;> simp_all

theorem freeze_deriv :
    HasDerivAt (fun t : ℝ => ev (fun a => x a + t * y a) F) (ev x (freeze y F)) 0 := by
  induction F with
  | lit r => exact hasDerivAt_const _ _
  | atom a =>
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (y a)).const_add (x a)
  | add _ _ hf hg => exact hf.add hg
  | mul f g hf hg => simpa using hf.mul hg

theorem freeze_congr {F G : Poly L} (he : ∀ t, ev t F = ev t G) :
    ev x (freeze y F) = ev x (freeze y G) := by
  have h := freeze_deriv x y F
  simp_rw [he] at h
  exact h.unique (freeze_deriv x y G)

theorem freeze_comm :
    ev x (freeze y (freeze z F)) = ev x (freeze z (freeze y F)) := by
  induction F with
  | lit | atom => rfl
  | add _ _ hf hg => simp only [freeze_add, ev_add, hf, hg]
  | mul _ _ hf hg => simp only [freeze_add, freeze_mul, ev_add, ev_mul, hf, hg]; ring

theorem iter_perm {xs ys : List (L → ℝ)} (hp : xs.Perm ys) :
    ev x (iter xs F) = ev x (iter ys F) := by
  induction hp generalizing x with
  | nil => rfl
  | cons _ _ ih => exact freeze_congr _ _ ih
  | swap => exact freeze_comm _ _ _ _
  | trans _ _ h₁ h₂ => exact (h₁ x).trans (h₂ x)

end Poly

namespace Calculus
open Poly
variable {Q L V P : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]
variable (C : Calculus Q L V P) (q : Q) (v : V) (vs : List V) (F : Poly L)

def dirAt (a : L) := C.pair (C.momentum q a) v

def frozen : Poly L := iter (vs.map (C.dirAt q)) F

@[simp] theorem frozen_nil : C.frozen q [] F = F := rfl
@[simp] theorem frozen_cons :
    C.frozen q (v :: vs) F = freeze (C.dirAt q v) (C.frozen q vs F) := rfl

theorem frozen_perm {vs ws : List V} (hp : vs.Perm ws) :
    C.val q (C.frozen q vs F) = C.val q (C.frozen q ws F) :=
  iter_perm _ F (hp.map (C.dirAt q))

theorem val_freeze : C.val q (freeze (C.dirAt q v) F) = C.pair (C.grad q F) v := by
  induction F with
  | lit => simp [val, grad]
  | atom => rfl
  | add _ _ hf hg => unfold val at *; simp only [freeze_add, ev_add, grad, map_add,
      LinearMap.add_apply, hf, hg]
  | mul _ _ hf hg =>
    unfold val at *
    simp only [freeze_mul, ev_add, ev_mul, grad, val, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hf, hg]
    ring

theorem val_frozen_cons :
    C.val q (C.frozen q (v :: vs) F) = C.pair (C.grad q (C.frozen q vs F)) v :=
  C.val_freeze _ _ _

#print axioms Poly.freeze_comm
#print axioms Poly.iter_perm
#print axioms frozen_perm
#print axioms val_frozen_cons
end Calculus
end Wheeler
