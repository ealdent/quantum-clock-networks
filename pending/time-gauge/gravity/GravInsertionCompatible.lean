import GravInsertionReach

/-! # The exact graph relation on the gravitational coordinate -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense law_pos)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

/-- A complex-linear action which intertwines the θ graph. We make
no boundedness assumption on any of its variance columns. -/
structure Compatible (V : Bivariate → Space) : Prop where
  add : ∀ p q, V (p+q) = V p + V q
  smul : ∀ (a : ℂ) p, V (a • p) = a • V p
  theta : ∀ p, ∀ᵐ t ∂μ, ∀ᵐ w ∂μ, V (X*p) t w = V p t w * w

variable {V : Bivariate → Space}

theorem Incoming.compatible {ι : Type*} {l : Filter ι} [l.NeBot] {u : Interaction}
    {r : Critical u} {c : ι → Test u} (h : Incoming u r l c V) : Compatible V :=
  ⟨h.add,h.smul,h.theta⟩

theorem Compatible.powers (h : Compatible V) (p : Bivariate) (n : ℕ) :
    Multiplies (V p) (X^n) (V (p * X^n)) := by
  induction n with
  | zero =>
    rw [pow_zero,mul_one]
    exact Eventually.of_forall fun t => Eventually.of_forall fun w => by
      rw [eval_one,eval_one,mul_one]
  | succ n ih =>
    rw [pow_succ',mul_left_comm p]
    filter_upwards [h.theta (p * X^n),ih] with t e f
    filter_upwards [e,f] with w a b
    rw [a,b,eval_mul,eval_X,eval_mul,eval_C]
    ring

theorem Compatible.guarded (h : Compatible V) (p : Bivariate) (n : ℕ) :
    Multiplies (V p) (guardPoly 0 n) (V (p * (1+X)^n)) := by
  have e (m : ℕ) : guardPoly 0 m = (1+X)^m := by
    rw [guardPoly,shield,shield,pow_zero,map_one,one_mul,Polynomial.map_pow,
      Polynomial.map_add,Polynomial.map_one,Polynomial.map_X]
  rw [e]
  induction n with
  | zero =>
    rw [pow_zero,mul_one]
    exact Eventually.of_forall fun t => Eventually.of_forall fun w => by
      rw [eval_one,eval_one,mul_one]
  | succ n ih =>
    let q := p * (1+X)^n
    have he : p * (1+X)^(n+1) = q + X*q := by unfold q; ring
    rw [he,h.add]
    filter_upwards [h.theta q,ih,Lp.coeFn_add (V q) (V (X*q))] with t a b c
    rw [c,Pi.add_apply]
    filter_upwards [a,b,Lp.coeFn_add (V q t) (V (X*q) t)] with w d f j
    change V q t w = _ at f
    rw [j,Pi.add_apply,d,f,pow_succ',eval_mul,eval_add,eval_one,eval_X,eval_mul,
      eval_add,eval_one,eval_C]
    ring

/-- Approximate an arbitrary output column together with all θ powers.
This is joint approximation, so the approximants can depend on both labels. -/
theorem Compatible.column (h : Compatible V) (p : Bivariate) :
    ∃ b : ℕ → Bivariate, ∀ n : ℕ, Tendsto (fun i => J (b i * X^n)) atTop
      (𝓝 (V (p * X^n))) := by
  obtain ⟨b,hb⟩ := synchronized (V p) (fun _ => 0) id (fun n => ⟨_,h.guarded p n⟩)
  exact ⟨b,fun n => hb _ _ (h.powers p n) (dominated_theta n)⟩

#print axioms Incoming.compatible
#print axioms Compatible.powers
#print axioms Compatible.guarded
#print axioms Compatible.column
end ADM.Quantum.GravJoint.Local
