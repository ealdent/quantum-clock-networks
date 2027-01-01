import SplitLimitModel

/-!
Scalar differentiation of the smeared functionals. The argument factors
through finite sums of scalar curves times fixed algebra elements. Thus the
trace only needs linearity, including on the smooth function algebra.
-/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {A B ι : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

private inductive Arc : (ℝ → A) → A → Prop
  | atom (a : A) {r : ℝ → ℝ} {d : ℝ} (hr : HasDerivAt r d 0) :
      Arc (fun t => r t • a) (d • a)
  | add {p q : ℝ → A} {a b : A} (hp : Arc p a) (hq : Arc q b) :
      Arc (fun t => p t + q t) (a+b)

namespace Arc

variable {p q : ℝ → A} {a b : A}

private theorem constant (a : A) : Arc (fun _ => a) 0 := by
  simpa only [one_smul, zero_smul] using atom a (hasDerivAt_const (0 : ℝ) (1 : ℝ))

private theorem lin (hp : Arc p a) (L : A →ₗ[ℝ] B) : Arc (fun t => L (p t)) (L a) := by
  induction hp with
  | atom a h => simp only [map_smul]; exact atom (L a) h
  | add _ _ h k => simp only [map_add]; exact h.add k

private theorem neg (hp : Arc p a) : Arc (fun t => -p t) (-a) :=
  hp.lin (-LinearMap.id)

private theorem sub (hp : Arc p a) (hq : Arc q b) : Arc (fun t => p t - q t) (a-b) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

private theorem mul (hp : Arc p a) (hq : Arc q b) :
    Arc (fun t => p t * q t) (a * q 0 + p 0 * b) := by
  induction hp with
  | @atom a r d hr =>
    induction hq with
    | @atom b s e hs =>
      have he (x y : ℝ) : (x • a) * (y • b) = (x*y) • (a*b) := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      simpa only [he, Pi.mul_apply, add_smul] using atom (a*b) (hr.mul hs)
    | @add u v c d _ _ hu hv =>
      simp only [mul_add]
      rw [add_add_add_comm]
      exact hu.add hv
  | @add u v c d _ _ hu hv =>
    simp only [add_mul]
    rw [add_add_add_comm]
    exact hu.add hv

private theorem trace (hp : Arc p a) (L : A →ₗ[ℝ] ℝ) :
    HasDerivAt (fun t => L (p t)) (L a) 0 := by
  induction hp with
  | atom x h =>
    simp only [map_smul, smul_eq_mul]
    exact h.mul_const _
  | add _ _ h k =>
    simp only [map_add]
    exact h.add k

end Arc

namespace Expr

variable [DecidableEq ι]

private theorem variation_zero (x : ι → A) (j : ι) (φ : A) :
    variation x j φ 0 = x := by
  funext i
  simp [variation]

private theorem value_arc (M : Model A) (x : ι → A) (e : Expr ι) (j : ι) (φ : A) :
    Arc (fun t => e.value M (variation x j φ t)) (e.tangent M x j φ) := by
  induction e with
  | coeff f => exact Arc.constant _
  | field i =>
    simp only [value, tangent, variation]
    simpa only [one_smul, zero_add, id_eq] using
      (Arc.constant (x i)).add (Arc.atom (if i = j then φ else 0) (hasDerivAt_id (0 : ℝ)))
  | add _ _ h k => exact h.add k
  | sub _ _ h k => exact h.sub k
  | mul _ _ h k => simpa only [value, tangent, variation_zero] using h.mul k
  | step o _ h => exact h.lin (M.act o)

/-- Exact first variation against any test field, before taking a limit. -/
theorem derivative (M : Model A) (hm : M.Parts) (x : ι → A)
    (e : Expr ι) (j : ι) (φ : A) :
    HasDerivAt (fun t => e.functional M (variation x j φ t))
      (M.trace ((e.euler j).value M x * φ)) 0 := by
  rw [← euler_identity M hm x e j φ]
  exact (value_arc M x e j φ).trace M.trace

end Expr

#print axioms Expr.derivative

end ADM.SplitLimit
