import Mathlib.Tactic.NoncommRing

/- At the calibrated angles the two blocks are scalar unitaries
and scalar multiples of the memory flip. The conditions below encode
only their action on the display. No restriction on a source state. -/
namespace Parity
variable {R : Type*} [Ring R]

theorem pullback (P Q U V W T Z : R)
    (pp : P*P=P) (qq : Q*Q=Q) (pq : P*Q=0) (qp : Q*P=0)
    (pz : P*Z=Z*P) (qz : Q*Z=Z*Q)
    (pu : P*U=U*P) (qv : Q*V=V*Q)
    (lo : W*Z*U=Z) (hi : T*Z*V= -Z) :
    (W*P+T*Q)*Z*(P*U+Q*V) = (P-Q)*Z := by
  have a : P*Z*P=Z*P := by rw [pz,mul_assoc,pp]
  have b : Q*Z*Q=Z*Q := by rw [qz,mul_assoc,qq]
  have c : P*Z*Q=0 := by rw [pz,mul_assoc,pq,mul_zero]
  have d : Q*Z*P=0 := by rw [qz,mul_assoc,qp,mul_zero]
  have e : W*P*Z*(P*U)=Z*P := by
    rw [mul_assoc W,← mul_assoc _ _ U, mul_assoc W, a, mul_assoc W, mul_assoc Z,pu,
        ← mul_assoc Z,← mul_assoc W, ← mul_assoc W,lo]
  have f : T*Q*Z*(Q*V)=-(Z*Q) := by
    rw [mul_assoc T,← mul_assoc _ _ V, mul_assoc T, b, mul_assoc T, mul_assoc Z,qv,
        ← mul_assoc Z,← mul_assoc T, ← mul_assoc T,hi,neg_mul]
  have g : W*P*Z*(Q*V)=0 := by
    rw [mul_assoc W, ← mul_assoc _ _ V, mul_assoc W,c,mul_zero,zero_mul]
  have h : T*Q*Z*(P*U)=0 := by
    rw [mul_assoc T, ← mul_assoc _ _ U, mul_assoc T,d,mul_zero,zero_mul]
  rw [add_mul,add_mul,mul_add,mul_add,e,f,g,h,zero_add,add_zero,sub_mul,pz,qz,sub_eq_add_neg]

theorem projected (X A Z : R) (xx : X*X=1) (xa : X*A= -(A*X))
    (xz : X*Z=Z*X) : A*Z+X*(A*Z)*X=0 := by
  rw [← mul_assoc X,xa,neg_mul,mul_assoc A,xz,neg_mul,mul_assoc,mul_assoc,xx,
    mul_one,add_neg_cancel]

theorem retain (P U V : R) (pu : P*U=U*P) (vu : V*U=1) :
    V*P*U=P := by
  rw [mul_assoc,pu,← mul_assoc,vu,one_mul]

theorem noDisagreement (P U : R) (pp : P*P=P) (pu : P*U=U*P) :
    (1-P)*U*P=0 ∧ P*U*(1-P)=0 := by
  constructor
  · rw [sub_mul,one_mul,sub_mul,pu,mul_assoc,pp,sub_self]
  · rw [pu,mul_sub,mul_one,mul_assoc,pp,sub_self]

#print axioms pullback
#print axioms projected
#print axioms retain
#print axioms noDisagreement
end Parity
