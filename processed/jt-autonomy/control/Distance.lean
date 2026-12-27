import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

namespace DistanceTest

/-- Disjoint support in a current algebra means commutation with the
    interior current. Its polynomials, hence the unread two-answer map,
    leave this effect invariant. -/
theorem fixed {A : Type*} [Ring A] (E V : A) (iv : V*V=1) (comm : E*V=V*E) :
    V*E*V = E := by rw [← comm,mul_assoc,iv,mul_one]

/-- Twice the projective pinching at V=P-Q equals the sum of the
    unchanged and conjugated expressions. No commutation is needed. -/
theorem pinching {A : Type*} [Ring A] (P E : A) :
    2*(P*E*P + (1-P)*E*(1-P)) = E + (2*P-1)*E*(2*P-1) := by
  noncomm_ring

/-- The norm distance to a fixed point of an isometry is at least
    half the distance to one's own image. -/
theorem lower {A : Type*} [NormedAddCommGroup A]
    (j : A → A) (iso : ∀ a b, ‖j a-j b‖=‖a-b‖)
    (e c : A) (hc : j c=c) : ‖e-j e‖ ≤ 2*‖e-c‖ := by
  have h := norm_add_le (e-c) (c-j e)
  rw [sub_add_sub_cancel] at h
  have k : ‖c-j e‖ = ‖e-c‖ := by
    rw [norm_sub_rev]
    have u := iso e c
    rwa [hc] at u
  rw [k] at h
  linarith

/-- Two states give exactly the same expectation x in a proposed
    apparatus. One target value is 1, the other is at most δ. -/
theorem collar (x y δ e : ℝ)
    (left : |1-x| ≤ e) (right : |y-x| ≤ e) (hy : y ≤ δ) :
    (1-δ)/2 ≤ e := by
  linarith [(abs_le.mp left).2, (abs_le.mp right).1]

/-- If the sign-flip has probability difference d from the reference,
    the unread binary measurement has half this difference. -/
theorem advantage (p q : ℝ) :
    (p+(1-(p+q)/2))/2 = 1/2+(p-q)/4 := by ring

#print axioms fixed
#print axioms pinching
#print axioms lower
#print axioms collar
#print axioms advantage
end DistanceTest
