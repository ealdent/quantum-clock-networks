import Mathlib.Tactic.Abel
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/- Static brane constitutive law. All transfer statements refer to
   stationary solutions and their signed flux channels. -/
noncomputable section
namespace Latch

def hermite (x : ℝ) := 3*x^2 - 2*x^3

theorem join : hermite 0 = 0 ∧ hermite 1 = 1 ∧
    6*(0:ℝ)*(1-0) = 0 ∧ 6*(1:ℝ)*(1-1) = 0 := by norm_num [hermite]

theorem ramp (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1) :
    0 ≤ hermite x ∧ hermite x ≤ 1 ∧ 0 ≤ 12*x*(1-x) ∧ 12*x*(1-x) ≤ 3 := by
  have hx := mul_nonneg lo (sub_nonneg.mpr hi)
  unfold hermite
  constructor
  · nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hi)]
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (1-x)) lo]
  constructor <;> nlinarith [sq_nonneg (2*x-1)]

theorem monotone (h z d r : ℝ) (hh : 0 ≤ h) (hz : z ≤ 1)
    (hd : 0 < d) (hr : 0 ≤ r) (hr' : r*d ≤ 3) :
    1/2 ≤ 1+r*(3*h-d/6*z) := by
  have a := mul_le_mul_of_nonneg_left hz (mul_nonneg hr hd.le)
  nlinarith [mul_nonneg hr hh]

theorem force (u m w : ℝ) (hw : 0 < 1+w) :
    (1+w)*(u+m-m*(w/(1+w))) = u+m+u*w := by
  have ne := hw.ne'
  field_simp
  ring

theorem spin_lapse (u w f : ℝ) (hw : 0 < 1+w) :
    u*(1+w)*(f/(1+w)) = u*f := by
  have ne := hw.ne'
  field_simp

theorem constraint (u p m : ℝ) :
    p^2+(u+m)^2-m^2 = p^2+u^2+2*u*m := by ring

theorem no_turn (u m k : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/10000)
    (hm : m ≤ 8) (hk : 3 < k) :
    8 < k^2-u^2-2*u*m := by
  nlinarith [mul_le_mul_of_nonneg_left hm hu]

theorem terminal (b m k : ℝ) (hb : 0 ≤ b) (h : b ≤ m) :
    k^2 ≤ k^2+m^2-b^2 := by nlinarith

/-- Anti-aligned xz axis n = (1,0,-1)/sqrt(2).
    H X H = -Z, so the Z coefficient of the rotated X comes entirely
    from the squared modulus of (1-q)/2. -/
theorem coefficient (x y : ℝ) (unit : x^2+y^2=1) :
    -(((1-x)/2)^2+(y/2)^2) = (x-1)/2 := by nlinarith

def zmean (b c x y : ℝ) := (b+c)/2*((x-1)/2)+(b-c)/2*((y-1)/2)

theorem contrast (b c x y : ℝ) :
    zmean b c x y - zmean b 0 x y = c*(x-y)/4 := by
  unfold zmean
  ring

theorem at_resonance (c : ℝ) :
    1/2 + zmean 0 c 1 (-1)/4 = 1/2+c/8 := by
  unfold zmean
  ring

theorem potential_tail (u k : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/10000)
    (hk : 3 < k) : 4*(16*u+u^2/2)/k ≤ 11/5000 := by
  apply (div_le_iff₀ (by linarith : 0 < k)).mpr
  nlinarith

theorem robust (x y e : ℝ) (hx : 1-4/1000 ≤ x) (hy : y ≤ -1+4/1000)
    (he : |e| ≤ 11/5000) :
    717/1250 ≤ 1/2 + zmean 0 (3/5) x y/4 - e/2 := by
  unfold zmean
  linarith [(abs_le.mp he).2]

theorem symmetry (a b : ℝ) (h : b = -a) : (a+b)/2=0 := by linarith

theorem sharp_axis (u v : ℝ) (h : u^2+v^2=1) :
    2*|u*v| ≤ 1 := by
  rw [mul_comm 2, ← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), ← abs_mul]
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (u+v), sq_nonneg (u-v)]

section
variable {R : Type*} [Ring R]

/-- Riccati numerator after removing common free phase. For A B^-1 = C
    we have C B=A and (A+B)=2 z F. Here D=V F and z is central. -/
theorem flux (z A B C D : R) (rel : C*B=A) (central : C*z=z*C) :
    (z*A+D)-C*(-z*B-D) = (z*A+z*A)+(1+C)*D := by
  rw [mul_sub, ← mul_assoc, mul_neg,central,neg_mul,mul_assoc z C B,rel,add_mul,one_mul]
  simp only [sub_neg_eq_add,sub_sub_eq_add_sub]
  abel

/-- X and Z are Pauli involutions. After normalization by two
    this shows that conjugation sends X to -Z. -/
theorem axis (X Z : R) (xx : X*X=1) (zz : Z*Z=1) (anti : Z*X=-(X*Z)) :
    (X-Z)*X*(X-Z) = -(Z+Z) := by
  rw [sub_mul,xx,anti,sub_neg_eq_add,mul_sub,add_mul,add_mul,one_mul,one_mul,
      mul_assoc X Z X,anti,mul_neg,← mul_assoc X X Z,xx,one_mul,
      mul_assoc X Z Z,zz,mul_one]
  abel

theorem conjugate_reduction (X Z U V : R) (z : Z*Z=1) :
    (Z*U*Z)*(Z*X*Z)*(Z*V*Z) = Z*(U*X*V)*Z := by
  simp only [mul_assoc]
  rw [← mul_assoc Z Z,z,one_mul,← mul_assoc Z Z,z,one_mul]

/-- Conservation through a diagonal tail transfer and its inverse. -/
theorem stable (Z T W : R) (h : Z*T=T*Z) (inv : W*T=1) :
    W*Z*T = Z := by
  rw [mul_assoc,h,← mul_assoc,inv,one_mul]

/-- The conserved material sign need not commute globally. A single
    commutator in the mixing region excludes such a global sign. -/
theorem mix (X Z : R) (h : X*Z ≠ Z*X) : (X-Z)*Z ≠ Z*(X-Z) := by
  rw [sub_mul,mul_sub]
  exact fun h' => h (sub_left_inj.mp h')

end
#print axioms join
#print axioms ramp
#print axioms monotone
#print axioms force
#print axioms spin_lapse
#print axioms constraint
#print axioms no_turn
#print axioms terminal
#print axioms coefficient
#print axioms contrast
#print axioms at_resonance
#print axioms potential_tail
#print axioms robust
#print axioms symmetry
#print axioms sharp_axis
#print axioms axis
#print axioms conjugate_reduction
#print axioms flux
#print axioms stable
#print axioms mix
end Latch
