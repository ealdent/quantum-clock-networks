import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/- Algebraic identities for the stationary Morse equation of a brane.
   No evolution parameter or initialization variable enters the model. -/
noncomputable section
namespace Brane

/-- Dilaton along the spatial geodesic has asymptotic coefficient u/2,
    u = B - m, where B is its value on the brane. -/
theorem geometry (p u m : ℝ) :
    p^2 + (m+u)^2 - m^2 = p^2 + 2*m*u + u^2 := by ring

/-- Derivative of the reduced energy with respect to brane mass, in
    cross-multiplied form. The difference formula is exact. -/
theorem mass_coupling (p u m n : ℝ) :
    (p^2 + 2*n*u + u^2) - (p^2 + 2*m*u + u^2) = 2*(n-m)*u := by ring

/-- u = 2 exp(-L), a = m+1/2, u' = -u, u'' = u.
    f,g,h,j stand for the first four jets of a smooth solution.
    Left side H_(a+1) D_a f, right side D_a H_a f. -/
theorem raising (a u f g h j : ℂ) :
    -(-j+(a+u)*h-2*u*g+u*f) + (u^2+(2*a+1)*u)*(-g+(a+u)*f) =
    -(-j+(u^2+(2*a-1)*u)*g+(-2*u^2-(2*a-1)*u)*f) +
    (a+u)*(-h+(u^2+(2*a-1)*u)*f) := by ring

/-- Reflection factor from a mass increment of one. -/
def step (a z : ℂ) := (a-z)/(a+z)

theorem refl (a z c d : ℂ) : ((a-z)*d)/((a+z)*c) = step a z*(d/c) := by
  unfold step
  rw [div_mul_div_comm]

def three (y z : ℂ) := step (y-1) z * step y z * step (y+1) z

def poly (y z : ℂ) := (y-1+z)*(y+z)*(y+1+z)

theorem ratio (y z : ℂ) : three y z = poly y (-z) / poly y z := by
  unfold three step poly
  simp only [div_mul_div_comm, sub_eq_add_neg]

theorem plus (y z : ℂ) (d : poly y z ≠ 0) (h : z^2=1-3*y^2) :
    three y z = 1 := by
  rw [ratio,div_eq_iff d]
  unfold poly
  linear_combination -2*z*h

theorem minus (y z : ℂ) (d : poly y z ≠ 0) (h : 3*z^2=1-y^2) :
    three y z = -1 := by
  rw [ratio,div_eq_iff d]
  unfold poly
  linear_combination 2*y*h

theorem double_resonance (y z : ℂ) (d : poly y z ≠ 0) (e : poly (y+4) z ≠ 0)
    (hy : 4*y^2-4*y=9) (hz : z^2=1-3*y^2) :
    three y z = 1 ∧ three (y+4) z = -1 := by
  refine ⟨plus _ _ d hz,minus _ _ e ?_⟩
  linear_combination 3*hz-2*hy

theorem witness (y : ℝ) (h : y=(1+Real.sqrt 10)/2) :
    2 < y ∧ 4*y^2-4*y=9 ∧ 0 < 3*y^2-1 := by
  have h1 := Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)
  have h2 := Real.sqrt_nonneg 10
  have h3 : 3 < Real.sqrt 10 := by nlinarith
  rw [h]
  constructor
  · linarith
  constructor <;> nlinarith

theorem nz (y k : ℝ) (hy : 2 < y) : poly (y:ℂ) (k*Complex.I) ≠ 0 := by
  unfold poly
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> intro h <;>
    have hr := congrArg Complex.re h <;> simp at hr <;> linarith

theorem exact (y k : ℝ) (h : y=(1+Real.sqrt 10)/2) (hk : k^2=3*y^2-1) :
    three (y:ℂ) (k*Complex.I) = 1 ∧ three ((y:ℂ)+4) (k*Complex.I) = -1 := by
  obtain ⟨hy,hy',_⟩ := witness y h
  have h1 := nz y k hy
  have h2 := nz (y+4) k (by linarith)
  push_cast at h2
  refine double_resonance _ _ h1 h2 (by exact_mod_cast hy') ?_
  have hc : (k:ℂ)^2=3*(y:ℂ)^2-1 := by exact_mod_cast hk
  rw [mul_pow,Complex.I_sq,hc]
  ring

/-- Cayley map for flux data. z = i*k, g = f', h = f'', V = potential.
    Cross-multiplied Riccati equation, with no division at nodes of f. -/
theorem riccati (z f g h V : ℂ) (ode : h = (z^2+V)*f) :
    2*z*((z*g+h)*(z*f-g)-(z*f+g)*(z*g-h)) =
    4*z^2*(z*f+g)*(z*f-g)+V*((z*f+g)+(z*f-g))^2 := by
  rw [ode]
  ring

/-- A nonzero boundary jet never encounters a Cayley pole. -/
theorem regular (f g k : ℝ) (hk : k ≠ 0) (nonzero : f ≠ 0 ∨ g ≠ 0) :
    (k:ℂ)*Complex.I*f-g ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [hk] at hr hi
  exact nonzero.elim (fun h => h hi) (fun h => h hr)

theorem local_error (u k : ℝ) (hu : 0 < u) (hu' : u ≤ 1/100)
    (hk : 3 < k) : 4*(2*8*u+u^2/2)/k ≤ 11/50 := by
  apply (div_le_iff₀ (by linarith : 0 < k)).mpr
  nlinarith

/-- Multiplying a reflection matrix by independent phases for the two spins
    and the common propagation factor drops out of the cross-product test. -/
theorem cross (a b c d a' b' c' d' s : ℂ) :
    (a*a'*c'*s)*(d*b'*d'*s) - (b*a'*d'*s)*(c*b'*c'*s) =
    (a*d-b*c)*(a'*b'*c'*d'*s^2) := by ring

def mean (c x y : ℝ) := c*(x-y)/2
def score (c x y : ℝ) := ((1+mean c x y)/2+1/2)/2

theorem readout (c : ℝ) : score c 1 (-1)=1/2+c/4 ∧ score c 1 1=1/2 := by
  unfold score mean
  constructor <;> ring

theorem spread (c x y ε : ℝ) (hc : 0 ≤ c) (hx : 1-x ≤ ε^2/2)
    (hy : 1+y ≤ ε^2/2) :
    1/2+c/4-c*ε^2/8 ≤ score c x y := by
  unfold score mean
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hx hy) hc]

theorem scalar_source (c u v : ℝ) :
    (1+c)/4*(u+v)+(1-c)/4*(u+v) = (u+v)/2 := by ring

section
variable {R : Type*} [Ring R]

theorem passive (s t e : R) (inv : t*s=1) (comm : e*s=s*e) :
    t*e*s=e := by
  rw [mul_assoc,comm,←mul_assoc,inv,one_mul]

theorem hidden (s t e p : R) (ps : p*s=s*p) (pt : p*t=t*p)
    (pe : p*e=e*p) (pp : p*p=p) :
    p*(t*e*s)*p + (1-p)*(t*e*s)*(1-p) = t*e*s := by
  have q : p*(t*e*s)=t*e*s*p := by
    rw [← mul_assoc, ← mul_assoc,pt,mul_assoc t,pe,mul_assoc t,mul_assoc e,ps]
    simp only [mul_assoc]
  rw [sub_mul,one_mul,mul_sub,mul_one,q]
  simp only [sub_mul,mul_assoc,pp]
  abel
end

#print axioms geometry
#print axioms mass_coupling
#print axioms raising
#print axioms refl
#print axioms ratio
#print axioms plus
#print axioms minus
#print axioms double_resonance
#print axioms witness
#print axioms nz
#print axioms exact
#print axioms riccati
#print axioms regular
#print axioms local_error
#print axioms cross
#print axioms readout
#print axioms spread
#print axioms scalar_source
#print axioms passive
#print axioms hidden
end Brane
