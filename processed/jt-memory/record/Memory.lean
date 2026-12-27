import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

noncomputable section
open Real
namespace InternalRecord

section Operator
variable {A : Type*} [Ring A]

/-- The sum and difference of an involution and its conjugate anticommute. -/
theorem split (q p : A) (hq : q*q = 1) (hp : p*p = 1) :
    (q+p)*(q-p)+(q-p)*(q+p) = 0 ∧
    (q+p)*(q+p)+(q-p)*(q-p) = 1+1+1+1 := by
  constructor
  · calc
      _ = q*q+q*q-(p*p+p*p) := by noncomm_ring
      _ = 0 := by rw [hq,hp,sub_self]
  · calc
      _ = q*q+q*q+p*p+p*p := by noncomm_ring
      _ = _ := by rw [hq,hp]

/-- The old truth b is a spectator. Any signed sum of the two
    components squares to identity (change the sign of b or d). -/
theorem witness (b c d : A) (bb : b*b = 1) (bc : c*b = b*c) (bd : d*b = b*d)
    (cd : c*d+d*c = 0) (sum : c*c+d*d=1) :
    (b*c+d)*(b*c+d) = 1 := by
  have a : b*c*(b*c)=c*c := by
    rw [← mul_assoc,mul_assoc b c b,bc,← mul_assoc,bb,one_mul]
  have j : b*c*d+d*(b*c) = 0 := by
    rw [← mul_assoc d b c,bd,mul_assoc,mul_assoc,← mul_add,cd,mul_zero]
  calc
    _ = b*c*(b*c)+(b*c*d+d*(b*c))+d*d := by noncomm_ring
    _ = 1 := by rw [a,j,add_zero,sum]

/-- Operators insensitive to a memory's energy phase see no rotation. -/
theorem commuting (r s q : A) (h : r*q=q*r) (hs : s*r=1) :
    s*q*r = q := by rw [mul_assoc,← h,← mul_assoc,hs,one_mul]
end Operator

/-- The opposite energies in the two logical states cancel common phase. -/
theorem differential (p q u e : ℝ) :
    (p+u)*e+(q+u)*(-e)=(p-q)*e ∧
    (p+u)*(-e)+(q+u)*e=-(p-q)*e := by constructor <;> ring

theorem controlled (m z a b : ℝ) :
    ((m+z)/2*a+(m-z)/2*b) - (m/2*a+m/2*b) = z*(a-b)/2 := by ring

/-- Fixed-axis score for a signed, preassigned decision rule. -/
def score (c x y : ℝ) : ℝ := 1/2+c*(cos x-cos y)/8

theorem decision (c x y : ℝ) :
    ((1+c*(cos x-cos y)/2)/2+(1-1/2))/2 = score c x y := by
  unfold score
  ring

theorem inverse (c x y : ℝ) : score c (-x) (-y) = score c x y := by simp [score]

theorem extremal (c : ℝ) : score c 0 π = 1/2+c/4 := by
  unfold score
  rw [cos_zero,cos_pi]
  ring

theorem magnitude (x y : ℝ) :
    (cos x-cos y)^2+(sin x-sin y)^2 = 4*sin ((x-y)/2)^2 := by
  rw [cos_sub_cos,sin_sub_sin]
  linear_combination 4*sin ((x-y)/2)^2 * sin_sq_add_cos_sq ((x+y)/2)

theorem quadratic (x : ℝ) : 1-x^2/2 ≤ cos x := by
  have h := abs_sin_le_abs (x:=x/2)
  have j := sq_le_sq.mpr h
  rw [show cos x = 1-2*sin (x/2)^2 by
    conv => lhs; rw [show x=2*(x/2) by ring, cos_two_mul']
    linarith [sin_sq_add_cos_sq (x/2)]
  ]
  linarith

theorem tolerance (c x y : ℝ) (hc : 0 ≤ c) :
    1/2+c/4-c*(x^2+(y-π)^2)/16 ≤ score c x y := by
  have hl := quadratic x
  have hr := quadratic (y-π)
  rw [cos_sub_pi] at hr
  unfold score
  linarith only [mul_le_mul_of_nonneg_left hl hc,mul_le_mul_of_nonneg_left hr hc]

theorem old_bound (p s : ℝ) (h : |p+s| ≤ 1) (k : |p-s| ≤ 1) :
    |p|+|s| ≤ 1 := by
  have a := abs_le.mp h
  have b := abs_le.mp k
  rw [abs_eq_max_neg,abs_eq_max_neg,max_add, max_le_iff]
  constructor <;> rw [add_max, max_le_iff] <;> constructor <;> linarith

theorem cos_budget (x y : ℝ) :
    |(cos x+cos y)/2|+|(cos x-cos y)/2| ≤ 1 := by
  apply old_bound
  · rw [show (cos x+cos y)/2+(cos x-cos y)/2=cos x by ring]
    exact abs_cos_le_one _
  · rw [show (cos x+cos y)/2-(cos x-cos y)/2=cos y by ring]
    exact abs_cos_le_one _

/-- Joint probabilities for the spectator, source and memory signs
    give these four inequalities when the spectator and source are uncorrelated. -/
theorem source_budget (r c : ℝ) (a : 0 ≤ 1+r+c) (b : 0 ≤ 1+r-c)
    (d : 0 ≤ 1-r+c) (e : 0 ≤ 1-r-c) : |r|+|c| ≤ 1 := by
  apply old_bound <;> apply abs_le.mpr <;> constructor <;> linarith

theorem amgm (x y : ℝ) : 2*√|x*y| ≤ |x|+|y| := by
  rw [abs_mul,Real.sqrt_mul (abs_nonneg _)]
  nlinarith [sq_nonneg (√|x| - √|y|),Real.sq_sqrt (abs_nonneg x),
    Real.sq_sqrt (abs_nonneg y)]

theorem two_records (r c x y : ℝ) (h : |r|+|c| ≤ 1) :
    √|r*((cos x+cos y)/2)| + √|c*((cos x-cos y)/2)| ≤ 1 := by
  linarith only [amgm r ((cos x+cos y)/2),amgm c ((cos x-cos y)/2),cos_budget x y,h]

theorem saturate (a r : ℝ) :
    r*a*((1+(2*a-1))/2)=r*a^2 ∧
    r*(1-a)*((1-(2*a-1))/2)=r*(1-a)^2 := by constructor <;> ring

theorem calibrated :
    score (3/5) 0 π = 13/20 ∧ score ((3/5)*(3/5)) 0 π = 59/100 ∧
    score (12/25) 0 (π/2) = 14/25 ∧ (1+(12/25:ℝ)*(cos 0+cos (π/2))/2)/2 = 31/50 := by
  norm_num [score,cos_zero,cos_pi,cos_pi_div_two]

#print axioms split
#print axioms witness
#print axioms commuting
#print axioms differential
#print axioms controlled
#print axioms decision
#print axioms inverse
#print axioms extremal
#print axioms magnitude
#print axioms quadratic
#print axioms tolerance
#print axioms old_bound
#print axioms cos_budget
#print axioms source_budget
#print axioms amgm
#print axioms two_records
#print axioms saturate
#print axioms calibrated
end InternalRecord
