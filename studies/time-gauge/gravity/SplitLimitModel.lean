import SplitLimitBase

/-!
Formal stencil operations and symbolic Euler pullback. The transpose identity
is the only property of a spatial operator used by the Euler recursion.
-/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

structure Model (A : Type) [CommRing A] [Algebra ℝ A] where
  coeff : R →ₐ[ℝ] A
  act : Op → Module.End ℝ A
  trace : A →ₗ[ℝ] ℝ

variable {A ι : Type} [CommRing A] [Algebra ℝ A]

def Model.Parts (M : Model A) : Prop :=
  ∀ (o : Op) (x y : A), M.trace (x * M.act o y) = M.trace (M.act o.adj x * y)

namespace Expr

def value (M : Model A) (x : ι → A) : Expr ι → A
  | .coeff f => M.coeff f
  | .field i => x i
  | .add p q => value M x p + value M x q
  | .sub p q => value M x p - value M x q
  | .mul p q => value M x p * value M x q
  | .step o p => M.act o (value M x p)

def functional (M : Model A) (e : Expr ι) (x : ι → A) : ℝ :=
  M.trace (e.value M x)

variable [DecidableEq ι]

def variation (x : ι → A) (j : ι) (φ : A) (t : ℝ) (i : ι) : A :=
  x i + t • (if i = j then φ else 0)

def tangent (M : Model A) (x : ι → A) (j : ι) (φ : A) : Expr ι → A
  | .coeff _ => 0
  | .field i => if i = j then φ else 0
  | .add p q => tangent M x j φ p + tangent M x j φ q
  | .sub p q => tangent M x j φ p - tangent M x j φ q
  | .mul p q => tangent M x j φ p * q.value M x + p.value M x * tangent M x j φ q
  | .step o p => M.act o (tangent M x j φ p)

/-- Spatial operations transpose onto the test weight. -/
def pull (j : ι) : Expr ι → Expr ι → Expr ι
  | .coeff _, _ => .coeff 0
  | .field i, w => if i = j then w else .coeff 0
  | .add p q, w => .add (pull j p w) (pull j q w)
  | .sub p q, w => .sub (pull j p w) (pull j q w)
  | .mul p q, w => .add (pull j p (.mul w q)) (pull j q (.mul w p))
  | .step o p, w => pull j p (.step o.adj w)

def euler (e : Expr ι) (j : ι) : Expr ι := pull j e (.coeff 1)

theorem pull_identity (M : Model A) (hm : M.Parts) (x : ι → A)
    (e : Expr ι) (j : ι) (φ : A) (w : Expr ι) :
    M.trace (w.value M x * e.tangent M x j φ) =
      M.trace ((pull j e w).value M x * φ) := by
  induction e generalizing w with
  | coeff f => simp [tangent, pull, value]
  | field i => by_cases h : i = j <;> simp [tangent, pull, value, h]
  | add p q hp hq => simp only [tangent, pull, value, mul_add, add_mul, map_add, hp, hq]
  | sub p q hp hq => simp only [tangent, pull, value, mul_sub, sub_mul, map_sub, hp, hq]
  | mul p q hp hq =>
    simp only [tangent, pull, value, mul_add, add_mul, map_add]
    rw [← hp (.mul w q), ← hq (.mul w p)]
    simp only [value]
    congr 2 <;> ring
  | step o e he =>
    rw [tangent, hm, pull, ← he]
    rfl

theorem euler_identity (M : Model A) (hm : M.Parts) (x : ι → A)
    (e : Expr ι) (j : ι) (φ : A) :
    M.trace (e.tangent M x j φ) = M.trace ((e.euler j).value M x * φ) := by
  simpa only [euler, value, map_one, one_mul] using
    pull_identity M hm x e j φ (.coeff 1)

end Expr

#print axioms Expr.pull_identity
#print axioms Expr.euler_identity

end ADM.SplitLimit
