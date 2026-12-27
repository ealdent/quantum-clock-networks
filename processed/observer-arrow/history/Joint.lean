import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/- The two clock signs here are local rotated axes. L and R
   are values of two disjoint conserved pointers. -/
namespace JointClock
variable {A : Type} [Ring A]

theorem factors (p q u v : A)
    (aa : p*q=q*p) (ab : p*v=v*p)
    (ba : u*q=q*u) (bb : u*v=v*u) :
    (p+u)*(q+v)=(q+v)*(p+u) := by
  simp only [add_mul, mul_add]
  rw [aa,ab,ba,bb]
  abel

theorem pairSigns (z x : A) (zz : z*z=1) (xx : x*x=1) (zc : z*x=x*z) :
    (z*x)*(z*x)=1 := by
  rw [← mul_assoc, mul_assoc z x z, ← zc, ← mul_assoc, zz, one_mul, xx]

/-- Two commuting rotations written as half sums, no division in the ring. -/
theorem bisectors (p q u v : A) :
    (p+q)*(u+v) - (p-q)*(u-v) = (p*v + q*u) + (p*v + q*u) := by
  simp only [add_mul, mul_add, sub_mul, mul_sub]
  abel

theorem bisectorSum (p q u v : A) :
    (p+q)*(u+v) + (p-q)*(u-v) = (p*u + q*v) + (p*u + q*v) := by
  simp only [add_mul, mul_add, sub_mul, mul_sub]
  abel

theorem clockScore (x z l r a b c : ℝ) (even : z+x=2*a) (odd : z-x=l*r*b^2) :
    z = a+l*r*b^2/2 ∧ x = a-l*r*b^2/2 ∧
    (z-x)*c*(2+c)/8 = l*r*(b^2*c*(2+c)/8) := by
  rw [odd]
  exact ⟨by linarith,by linarith,by ring⟩

theorem pooling (a b d : ℝ) :
    ((a+d*b^2/2)+(a-d*b^2/2))/2=a := by ring

/-- The conditional order difference survives readout errors with the
    product of the biases, under the independent symmetric error model. -/
theorem noisy (u v gap : ℝ) :
    ((1-u)*(1-v)+u*v)*gap + (u*(1-v)+v*(1-u))*(-gap)
      = (1-2*u)*(1-2*v)*gap := by ring

theorem numbers :
    ((675:ℝ)/1156)*(16/25)*(2+16/25)/8 = 1782/14450 := by norm_num

#print axioms factors
#print axioms pairSigns
#print axioms bisectors
#print axioms bisectorSum
#print axioms clockScore
#print axioms pooling
#print axioms noisy
#print axioms numbers
end JointClock
