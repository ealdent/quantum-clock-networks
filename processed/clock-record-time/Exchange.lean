import Mathlib.Tactic.NoncommRing

/- Put a = iA and b = iB. All normalization factors are cleared. -/
namespace ExchangeTest
variable {R : Type*} [Ring R]
def diff (a b : R) : R := (1-a)*b*(1+a)-(1+a)*b*(1-a)
theorem opposite (a b : R) : diff a b = -diff b a := by
  unfold diff
  noncomm_ring
theorem complete_flip (a b : R) (ha : a*a = -1) :
    (1-a)*diff b a*(1+a) = 4*(b + a*b*a) := by
  calc
    _ = 4*(b+a*b*a) + 2*((a-1)*b*(1+a*a) - (1+a*a)*b*(1+a)) := by
          unfold diff
          noncomm_ring
    _ = _ := by simp [ha]
theorem same_unread (a x : R) :
    (1-a)*x*(1+a) + (1+a)*x*(1-a) = 2*(x-a*x*a) := by
  noncomm_ring
theorem same_leakage (a p q : R) (hp : p*q = 0) (hq : q*p = 0) :
    p*((1-a)*q*(1+a))*p = p*(q-a*q*a)*p := by
  calc
    _ = p*(q-a*q*a)*p + (p*q)*a*p - p*a*(q*p) := by noncomm_ring
    _ = _ := by simp [hp,hq]
end ExchangeTest
#print axioms ExchangeTest.opposite
#print axioms ExchangeTest.complete_flip
#print axioms ExchangeTest.same_unread
#print axioms ExchangeTest.same_leakage
