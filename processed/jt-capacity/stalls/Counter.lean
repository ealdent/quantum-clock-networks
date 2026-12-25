import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Physical parameter pair m = -1, b = 1/2.  No exterior black-hole
   horizon is present along the bounded oscillation or critical end. -/
noncomputable section
namespace JTCounter

def u (r : ℝ) := r^2+(r-2)*(3-r)/100
def ds (r : ℝ) := (198*r+5)/100
def prod (r : ℝ) := (u r+1)*(u r-1/2)
def dprod (r : ℝ) := ds r*(2*u r+1/2)
def force (r : ℝ) := r*ds r/2
def dforce (r : ℝ) := (396*r+5)/200
def slope (r : ℝ) := 2*dforce r*prod r - force r*dprod r

/-- The exact positive-coefficient expansion of D-N². -/
theorem dominant (r : ℝ) (hr : 2 ≤ r) : (force r)^2 < prod r := by
  let t := r-2
  have ht : 0 ≤ t := sub_nonneg.mpr hr
  have h : prod r - (force r)^2 =
      1.4199+2.1253*t+0.675075*t^2+0.0495*t^3 := by
    unfold prod force u ds t
    ring
  rw [← sub_pos,h]
  positivity

/-- E = 2N'D - ND' controls q' for q = p/ρ. -/
theorem increasing (r : ℝ) (hr : 2 ≤ r) : 0 < slope r := by
  let t := r-2
  have ht : 0 ≤ t := sub_nonneg.mpr hr
  have h : slope r =
      2.79415+8.678023*t+5.716656*t^2+1.139391*t^3+0.049005*t^4 := by
    unfold slope dforce prod force dprod u ds t
    ring
  rw [h]
  positivity

theorem gentle (r : ℝ) (hr : 2 ≤ r) : r*slope r < 2*prod r*force r := by
  let t := r-2
  have ht : 0 ≤ t := sub_nonneg.mpr hr
  have h : 2*prod r*force r - r*slope r =
      134.7617+392.686504*t+482.646817*t^2+318.396005*t^3+
        118.403505*t^4+23.483196*t^5+1.940598*t^6 := by
    unfold slope dforce prod force dprod u ds t
    ring
  rw [← sub_pos,h]
  positivity

theorem ratio (r l w q : ℝ) (hr : 2 ≤ r) (hl : 0 < l) (hw : 0 < w)
    (norm : (l*w)^2 = prod r) (junction : q*(l*w)=force r) :
    0 < q ∧ q < 1 := by
  have h : 0 < force r := by
    have : 0 < r := by linarith
    unfold force ds
    positivity
  have k := dominant r hr
  rw [← norm] at k
  have j : force r < l*w := by nlinarith [mul_pos hl hw]
  exact ⟨pos_of_mul_pos_left (junction.symm ▸ h) (mul_pos hl hw).le,
    lt_of_mul_lt_mul_right (by rw [junction,one_mul]; exact j) (mul_pos hl hw).le⟩

theorem sound (r q dq : ℝ) (hr : 2 ≤ r) (pq : 0 < q) (uq : q < 1)
    (h : dq*(2*prod r*force r)=q*slope r) :
    0 < q-r*dq/(1+q) ∧ q-r*dq/(1+q) < 1 := by
  have rp : 0 < r := by linarith
  have fp : 0 < force r := by unfold force ds; positivity
  have pp : 0 < prod r := lt_trans (sq_pos_of_pos fp) (dominant r hr)
  have dp : 0 < dq := pos_of_mul_pos_left
    (show 0 < dq*(2*prod r*force r) by rw [h]; exact mul_pos pq (increasing r hr))
    (by positivity)
  have z : r*dq < q := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*prod r*force r by positivity)
    rw [mul_assoc r dq,h]
    linarith [mul_lt_mul_of_pos_left (gentle r hr) pq]
  rw [sub_pos,div_lt_iff₀ (by positivity)]
  exact ⟨by nlinarith,lt_of_le_of_lt (sub_le_self _ (by positivity)) uq⟩

/-- v² = V, a = V'/2 on a harmonic orbit including both turns. -/
theorem returning (c s : ℝ) (unit : s^2 + c^2 = 1) :
    let r := (5+c)/2
    let v := -s/20
    let a := -c/200
    v^2 = (r-2)*(3-r)/100 ∧ r*(r+a) = force r := by
  dsimp
  unfold force ds
  exact ⟨by linarith,by ring⟩

def D (j r : ℝ) := (9/(16*j^2)-1)*r^4-r^2/4+j^2/4

/-- Critical double root and transverse displacement term. -/
theorem factor (j r : ℝ) (hj : 0 < j) :
    D j r = ((r^2-1)^2+(1/2-j^2)*(9*r^4/j^2-2))/8 := by
  unfold D
  field_simp
  ring

theorem tangent (j r : ℝ) (hj : 0 < j) (eq : j^2 = 1/2) :
    D j r = (r^2-1)^2/8 := by
  rw [factor _ _ hj, eq]
  ring

/-- Static data at r=1 satisfy the force junction without dividing by v. -/
theorem equilibrium (j : ℝ) (h : j^2 = 1/2) :
    let l := 2*j
    let w := j
    l^2 = 2 ∧ w^2 = 1/2 ∧ l-w=j ∧ l*w=1 := by
  dsimp
  exact ⟨by linarith, h, by ring, by linarith⟩

/-- Same total momentum, adjacent mode gap with fixed rotor inertias. -/
theorem neighboring (n I : ℝ) (hn : 1 < n) (hi : 0 < I) :
    ((2*n)^2+n^2)/(2*I*n^2) = 5/(2*I) ∧
    5/(2*I) - ((2*n-1)^2+(n+1)^2)/(2*I*n^2) = (n-1)/(I*n^2) ∧
    (2*n-1)+(n+1)=2*n+n := by
  have hp : 0 < n := by linarith
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · ring

#print axioms dominant
#print axioms increasing
#print axioms gentle
#print axioms ratio
#print axioms sound
#print axioms returning
#print axioms factor
#print axioms tangent
#print axioms equilibrium
#print axioms neighboring
end JTCounter
