import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace ClockRead
/- Relative exponents of i on the two named probes. No index is a time. -/
abbrev Point := Fin 4 × Fin 4
def cycleA (t : Fin 4) : Point := (t, 2*t)
def cycleB (t : Fin 4) : Point := (2*t,t)
def grid (u v : Fin 2) : Point := (⟨2*u.val,by omega⟩,⟨2*v.val,by omega⟩)
def twice (p : Point) : Point := (2*p.1,2*p.2)

theorem first_cycle (a b : Fin 4) :
    cycleA (a+b) = ((cycleA a).1+(cycleA b).1, (cycleA a).2+(cycleA b).2) := by
  fin_cases a <;> fin_cases b <;> decide
theorem grid_double (a b : Fin 2) : twice (grid a b) = (0,0) := by
  fin_cases a <;> fin_cases b <;> decide
theorem cycle_double : twice (cycleA 1) ≠ (0,0) := by decide
theorem origin_only (a b : Fin 4) (h : cycleA a = cycleB b) : a = 0 ∧ b = 0 := by
  fin_cases a <;> fin_cases b <;> revert h <;> decide
theorem no_common_step {T : Type*} (ray : Point → T) (inj : Function.Injective ray)
    (step : T → T) (a b : Fin 4)
    (ha : step (ray (0,0)) = ray (cycleA a))
    (hb : step (ray (0,0)) = ray (cycleB b)) : a = 0 ∧ b = 0 :=
  origin_only a b (inj (ha.symm.trans hb))
def overlapNumerator (x y : Fin 4) : Nat :=
  if x = y then 2 else if (x.val+y.val)%2 = 1 then 1 else 0
def overlap4 (p q : Point) : Nat :=
  overlapNumerator p.1 q.1 * overlapNumerator p.2 q.2
theorem primitive_overlap (a b : Fin 4) (ha : a.val%2=1) (hb : b.val%2=1) :
    overlap4 (cycleA a) (cycleB b) = 1 := by
  fin_cases a <;> fin_cases b <;> revert ha hb <;> decide

theorem no_grid_generator (a b : Fin 2) :
    twice (grid a b) = grid 0 0 ∧ twice (grid a b) ≠ grid 1 0 := by
  rw [grid_double]
  decide

/- Tensor decomposition checked modulo four on every pair of labels. -/
def chars (p : Point) (a b : Fin 2) : Fin 4 :=
  p.1 * ⟨a.val, by omega⟩ + p.2 * ⟨b.val, by omega⟩
theorem fourier_separates (a b c d : Fin 2)
    (h : chars (cycleA 1) a b = chars (cycleA 1) c d) : a=c ∧ b=d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> revert h <;> decide

/- The sign sum is exactly the real part of a fourth root. -/
def re4 (a : Fin 4) : Int := if a=0 then 1 else if a=2 then -1 else 0
theorem root_sum (a : Fin 4) :
    re4 0 + re4 a + re4 (2*a) + re4 (3*a) = if a=0 then 4 else 0 := by
  fin_cases a <;> decide

section
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
theorem common_error (d a b : R) (h : d ≤ a+b) : d ≤ 2*a ∨ d ≤ 2*b := by
  by_cases h1 : d ≤ 2*a
  · exact Or.inl h1
  · right; linarith

/- Aggregation of weighted disk constraints, coordinate signs chosen separately. -/
theorem add_disk (x y z w r s : R) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hu : x^2+y^2 ≤ r^2) (hv : z^2+w^2 ≤ s^2) :
    (x+z)^2+(y+w)^2 ≤ (r+s)^2 := by
  have hcross : x*z+y*w ≤ r*s := by
    have hp := mul_le_mul hu hv (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    by_contra! hc
    have ht := mul_self_lt_mul_self (mul_nonneg hr hs) hc
    nlinarith only [hp,ht,sq_nonneg (x*w-y*z)]
  nlinarith
theorem archive (x y f g c : R) (hc : 0 ≤ c) (hc2 : c^2 = 2)
    (hd : x^2+y^2 ≤ 1) (ha : 4*f ≤ 3+x) (hb : 4*g ≤ 3+y) :
    (f+g)/2 ≤ (6+c)/8 := by
  have h : x+y ≤ c := by
    by_contra! hx
    nlinarith [mul_self_lt_mul_self hc hx, sq_nonneg (x-y)]
  linarith
theorem archive_end (x y f g : R) (hd : x^2+y^2 ≤ 1)
    (ha : 4*f ≤ 3+x) (hb : 4*g ≤ 3+y) (hf : f = 1) : 4*g ≤ 3 := by
  have hx : 1 ≤ x := by linarith
  have hy : y ≤ 0 := by
    by_contra! h
    nlinarith [mul_self_le_mul_self (show (0:R) ≤ 1 by norm_num) hx, mul_pos h h]
  linarith
theorem flat_bound (d s f a b : R) (h : d*f ≤ (a+b)^2)
    (ha : a^2 = s) (hb : b^2 = (d-1)*(1-s)) :
    d*f ≤ s+(d-1)*(1-s)+2*a*b := by nlinarith
theorem perfect (d s a b : R) (hd : 1 < d) (h : d ≤ (a+b)^2)
    (ha : a^2 = s) (hb : b^2 = (d-1)*(1-s)) : d*s = 1 := by
  have key : ((d-1)*a-b)^2 = (d-1)*(d-(a+b)^2) := by
    have e : (d-1)*a^2+b^2=d-1 := by rw [ha,hb]; ring
    linear_combination d*e
  have h0 : (d-1)*a = b := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ d-1 by linarith) (show d-(a+b)^2 ≤ 0 by linarith)
    nlinarith [sq_nonneg ((d-1)*a-b)]
  rw [← h0, mul_pow, ha] at hb
  have eq : (d-1)*(d*s-1) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by linarith))
omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem instrument (d a b : R) (h : a^2+(d-1)*b^2=1) :
    (a+(d-1)*b)^2 + (d-1)*(a-b)^2 = d := by
  linear_combination d*h
end
end ClockRead
#print axioms ClockRead.first_cycle
#print axioms ClockRead.grid_double
#print axioms ClockRead.cycle_double
#print axioms ClockRead.origin_only
#print axioms ClockRead.no_common_step
#print axioms ClockRead.primitive_overlap
#print axioms ClockRead.no_grid_generator
#print axioms ClockRead.fourier_separates
#print axioms ClockRead.root_sum
#print axioms ClockRead.common_error
#print axioms ClockRead.add_disk
#print axioms ClockRead.archive
#print axioms ClockRead.archive_end
#print axioms ClockRead.flat_bound
#print axioms ClockRead.perfect
#print axioms ClockRead.instrument

namespace ClockRead
section
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem mandated_loss (x y b c r : R)
    (h : x*y ≤ r+b*c) (h1 : x^2+b^2=1) (hx : x=1)
    (hy : 0 ≤ y) : y^2 ≤ r^2 := by
  have hb : b=0 := by rw [hx] at h1; nlinarith
  rw [hb,zero_mul,add_zero,hx,one_mul] at h
  nlinarith [mul_self_le_mul_self hy h]
end
end ClockRead
#print axioms ClockRead.mandated_loss
