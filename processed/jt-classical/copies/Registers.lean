import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

noncomputable section
open Real
namespace Registers

/- The stable signs are z,w,y. Their simultaneous complement is F.
   The two satellite agreements are z*w,z*y. -/
def mass (c r a z w y : ℝ) :=
  (1+c*a*z)*(1+r*z*w)*(1+r*z*y)/16

theorem complement (c r a z w y : ℝ) :
    mass c r (-a) (-z) (-w) (-y) = mass c r a z w y := by
  unfold mass
  ring

theorem projected (c r a z w y : ℝ) :
    (mass c r a z w y + mass c r (-a) z w y)/2 = mass 0 r a z w y := by
  unfold mass
  ring

theorem marginal (c r a z : ℝ) :
    mass c r a z 1 1 + mass c r a z 1 (-1) +
    mass c r a z (-1) 1 + mass c r a z (-1) (-1) = (1+c*a*z)/4 := by
  unfold mass
  ring

theorem parity_basis (c r a s l m : ℝ) (hs : s^2=1) :
    mass c r a s (s*l) (s*m) = (1+c*a*s)*(1+r*l)*(1+r*m)/16 := by
  unfold mass
  rw [show r*s*(s*l)=r*l by linear_combination r*l*hs,
      show r*s*(s*m)=r*m by linear_combination r*m*hs]

/-- Marker projections remove only the c-dependent component. -/
theorem block (c r b a z w y : ℝ) :
    ((1+b)*mass c r a z w y + (1+b)*mass c r (-a) z w y)/2 =
      (1+b)*mass 0 r a z w y := by unfold mass; ring

/-- A blind independent fair flag eliminates an off-diagonal entry.
    One differing sign suffices. -/
theorem twirl (u : ℂ) (x y : ℂ) (hx : x^2=1) (h : y = -x) :
    (u+x*u*y)/2 = 0 := by
  rw [h, show x*u*(-x)=-(x^2)*u by ring,hx]
  ring

theorem diagonal (u x : ℂ) (hx : x^2=1) : (u+x*u*x)/2=u := by
  rw [show x*u*x=x^2*u by ring,hx]
  ring

section Algebra
variable {A : Type*} [Ring A]

theorem flag (u v d p : A) (hd : d*d=1) (hp : d*p=p*d) :
    (d*u*d)*p*(d*v*d)=d*(u*p*v)*d := by
  have h : d*p*d=p := by rw [hp,mul_assoc,hd,mul_one]
  calc
    _ = d*u*(d*p*d)*v*d := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

/-- An arbitrary branch element commuting with the three signs also
    commutes with their joint indicator product. -/
theorem joint (u x y z : A) (hx : u*x=x*u) (hy : u*y=y*u) (hz : u*z=z*u) :
    u*(x*y*z)=x*y*z*u := by
  rw [← mul_assoc,← mul_assoc,hx,mul_assoc x u y,hy]
  simp only [mul_assoc,hz]

/-- A second interrogation at another locked section gives the same
    sign, since a forbidden transition has zero amplitude. -/
theorem reread (u p q : A) (orth : q*p=0) (h : u*p=p*u) :
    q*u*p = 0 := by
  rw [mul_assoc,h,← mul_assoc,orth,zero_mul]
end Algebra

/-- These four terms are the equal-weight k=0,1,1,2 spectator sectors. -/
def one (x y z : ℝ) := (cos x + 2*cos y + cos z)/4
def two (x y z : ℝ) := (2+cos (x+y)+cos (y+z))/4
def three (x y z : ℝ) := (cos (x+y+z) + 3*cos y)/4

theorem singleMean (c p q : ℝ) : ((c*p+(-c)*q)/2) = c*((p-q)/2) := by ring

theorem cos_sub_comm (x y : ℝ) : cos (x-y) = cos (y-x) := by
  rw [← cos_neg,neg_sub]

/-- Pairing a string of weight k with its complement. -/
theorem triple (p q r s : ℝ) :
    (cos (s-p)+3*cos (r-q)+3*cos (q-r)+cos (p-s))/8 =
      three (q-p) (r-q) (s-r) := by
  unfold three
  rw [show q-p+(r-q)+(s-r)=s-p by ring,cos_sub_comm q r,cos_sub_comm p s]
  ring

theorem pair (p q r s : ℝ) :
    (cos (r-p)+cos (s-q)+4+cos (p-r)+cos (q-s))/8 =
      two (q-p) (r-q) (s-r) := by
  unfold two
  rw [show q-p+(r-q)=r-p by ring,show r-q+(s-r)=s-q by ring,
    cos_sub_comm p r,cos_sub_comm q s]
  ring

theorem baseline (x a : ℝ) (h : |x| ≤ a) : 1-a^2/2 ≤ cos x := by
  have s := sq_le_sq.mpr (h.trans (le_abs_self _))
  linarith [Real.one_sub_sq_div_two_le_cos (x:=x)]

theorem deviations (x y z a : ℝ) (hx : |x| ≤ a) (hy : |y| ≤ a)
    (hz : |z| ≤ a) :
    1-a^2/2 ≤ one x y z ∧ 1-a^2 ≤ two x y z ∧ three x y z ≤ 1 ∧ -1 ≤ three x y z := by
  have h := baseline (x+y) (2*a) (by linarith [abs_add_le x y])
  have g := baseline (y+z) (2*a) (by linarith [abs_add_le y z])
  unfold one two three
  exact ⟨by linarith [baseline x a hx,baseline y a hy,baseline z a hz],
    by linarith, by linarith [cos_le_one (x+y+z),cos_le_one y],
    by linarith [neg_one_le_cos (x+y+z),neg_one_le_cos y]⟩

theorem shift (x y z : ℝ) :
    one (x-π) (y-π) (z-π) = -one x y z ∧
    two (x-π) (y-π) (z-π) = two x y z ∧
    three (x-π) (y-π) (z-π) = -three x y z := by
  unfold one two three
  rw [show x-π+(y-π)+(z-π)=x+y+z-π-π-π by ring,
    show x-π+(y-π)=x+y-π-π by ring, show y-π+(z-π)=y+z-π-π by ring]
  simp only [cos_sub_pi]
  exact ⟨by ring,by ring,by ring⟩

theorem majority (x y z : ℝ) (hx : x^2=1) (hy : y^2=1) (hz : z^2=1) :
    ((x+y+z-x*y*z)/2)^2=1 ∧
      ((x+y+z-x*y*z)/2)*(x+y+z)=(3+x*y+y*z+x*z)/2 := by
  constructor <;> ring_nf <;> simp only [hx,hy,hz] <;> ring

/-- Primary sign, satellite sign, agreement, majority score, and
    majority score for the distinct independently repeated source. -/
theorem threeSigns (x y z u v w : ℝ)
    (hx : |x| ≤ 0.038) (hy : |y| ≤ 0.038) (hz : |z| ≤ 0.038)
    (hu : |u-π| ≤ 0.14) (hv : |v-π| ≤ 0.14) (hw : |w-π| ≤ 0.14) :
    let a := (one x y z - one u v w)/2
    let b := (two x y z + two u v w)/2
    let d := (three x y z - three u v w)/2
    0.6492 < 1/2+0.6*a/4 ∧ 0.5895 < 1/2+0.36*a/4 ∧
    0.7968 < (1+0.6*b)/2 ∧ 0.6371 < 1/2+(1.32*a-0.216*d)/8 ∧
    0.6968 < 1/2+(1.8*a-0.216*d)/8 := by
  obtain ⟨a,b,c,_⟩ := deviations x y z _ hx hy hz
  obtain ⟨r,s,_,t⟩ := deviations _ _ _ _ hu hv hw
  obtain ⟨f,g,j⟩ := shift u v w
  rw [f] at r
  rw [g] at s
  rw [j] at t
  dsimp
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

#print axioms complement
#print axioms projected
#print axioms marginal
#print axioms parity_basis
#print axioms block
#print axioms twirl
#print axioms diagonal
#print axioms flag
#print axioms joint
#print axioms reread
#print axioms singleMean
#print axioms cos_sub_comm
#print axioms triple
#print axioms pair
#print axioms baseline
#print axioms deviations
#print axioms shift
#print axioms majority
#print axioms threeSigns
end Registers
