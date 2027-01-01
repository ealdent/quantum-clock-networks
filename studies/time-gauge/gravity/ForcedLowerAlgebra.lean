import ForcedMetricAlgebra

/-! # Momentum of a covariant metric entry divided by the volume density -/
noncomputable section
namespace ADM.Quantum.Forced
set_option maxHeartbeats 850000

variable {A : Type} [CommRing A] [Algebra ℝ A] {C : Chart A} (m : Metric C)

/-- Tensor momentum of w qᵢⱼ. The scalar momentum vanishes. -/
def lowerP (i j : I) : Tensor A :=
  m.w • (selector i j - (half A * m.q i j) • m.b)

theorem lowerP_sym (i j : I) : Sym (lowerP m i j) := by
  intro a b
  simp only [lowerP,Pi.smul_apply,Pi.sub_apply,selector_sym i j a b,m.sb a b]

theorem lowerP_pair (i j : I) {h : Tensor A} (hs : Sym h) :
    pair (lowerP m i j) h = m.dw (both m.b h) * m.q i j + m.w * h i j := by
  rw [lowerP,scale_pair,sub_pair,scale_pair,pair_selector i j hs,Symbol.dw_eq]
  ring

theorem lowerP_trace (i j : I) :
    pair m.q (lowerP m i j) = -(m.w * (half A * m.q i j)) := by
  rw [lowerP,pair_mul,pair_sub,pair_mul,m.trace_dim,pair_comm _ (selector i j),
    pair_selector _ _ m.sq]
  linear_combination -(m.w*m.q i j) * (two_half (R := A))

theorem lowerP_action (N : A) (i j : I) :
    Symbol.A m N (lowerP m i j,0) =
      ((N*m.w^2) • (both m.q (selector i j) - ((half A)^2 * m.q i j) • m.q), 0) := by
  rw [Symbol.A_eq]
  apply Prod.ext
  · funext a b
    simp only [Symbol.K,lowerP_trace]
    simp only [lowerP,both_mul,both_sub,m.lower_inverse,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    linear_combination (N*m.w^2*half A*m.q i j*m.q a b) * (two_half (R := A))
  · simp

theorem lowerP_contract (N : A) (i j k l : I) :
    Symbol.contract (lowerP m i j,0) (Symbol.A m N (lowerP m k l,0)) =
      N*m.w^3*(half A * (m.q k i * m.q l j + m.q k j * m.q l i) -
        (half A - (half A)^3) * m.q i j * m.q k l) := by
  rw [lowerP_action,Symbol.contract,zero_mul,add_zero,pair_mul,pair_sub,pair_mul,
    pair_comm _ m.q,lowerP_trace,pair_both _ _ _ m.sq,
    pair_selector _ _ (both_sym _ (lowerP_sym _ _ _))]
  simp only [lowerP,both_mul,both_sub,m.lower_inverse,Pi.smul_apply,Pi.sub_apply,
    smul_eq_mul,both_selector]
  ring

#print axioms lowerP_pair
#print axioms lowerP_action
#print axioms lowerP_contract
end ADM.Quantum.Forced
