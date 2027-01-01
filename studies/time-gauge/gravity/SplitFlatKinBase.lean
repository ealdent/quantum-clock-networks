import SplitFlatTail

/-! # Traceless diagonal directions in the ADM kinetic term -/
noncomputable section
namespace ADM.Split.FlatPair.Kin
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped ComplexConjugate
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}


def axis (x : Cell n) (a : Vec ℝ) (p : Bool) : Raw n :=
  fun y => if y.1 = x ∧ y.2.1.1 = y.2.1.2 ∧ y.2.2 = p then a y.2.1.1 else 0

def pair (a b : Vec ℝ) : ℝ := ∑ i, a i * b i

private theorem expanded (e : E) (v : Raw n) (s : Cell n) :
    (expand n e s).eval v = read v s e := eval_expand v e s

private theorem start (z v : Raw n) : line z v 0 = z := by
  funext i
  simp [line]

private theorem rest (x : Cell n) (a : Vec ℝ) (t : ℝ) :
    (grid n kinetic).eval (line (diagStep n) (axis x a false) t) = 0 := by
  have hp (s : Cell n) (i j : I) :
      read (line (diagStep n) (axis x a false) t) s (p i j) = 0 := by
    simp [read_p, momentumAt, line, diagStep, axis]
  simp only [grid, Block.eval_scale, Block.eval_collect, expanded, kinetic, pairE, read_mul,
    read_minus, read_total, hp, zero_mul, mul_zero, sum_const_zero, sub_zero]

private theorem metric (x s : Cell n) (a : Vec ℝ) (t : ℝ) (i j : I) :
    read (line (diagStep n) (axis x a true) t) s (q i j) = delta i j := by
  simp only [q, symField, read_mul, read_half, read_add, id_eq, read_letter, line, diagStep,
    axis, Bool.false_eq_true, and_false, ↓reduceIte, mul_zero, add_zero, delta_sym j i]
  ring

private theorem kick (x s : Cell n) (a : Vec ℝ) (t : ℝ) (i j : I) :
    read (line (diagStep n) (axis x a true) t) s (p i j) =
      if s = x then (if i = j then t * a i else 0) else 0 := by
  by_cases h : i = j
  · subst j
    by_cases e : s = x <;> simp [read_p, momentumAt, line, diagStep, axis, e]
    ring
  simp [read_p, momentumAt, line, diagStep, axis, h, Ne.symm h]

private theorem motion_site (x s : Cell n) (a : Vec ℝ) (ha : ∑ i, a i = 0) (t : ℝ) :
    read (line (diagStep n) (axis x a true) t) s kinetic =
      if s = x then t^2 * pair a a else 0 := by
  let v := line (diagStep n) (axis x a true) t
  have hd : read v s deltaE = 1 := by
    simp [v, deltaE, read_minus, read_mul, read_add, metric, delta]
  have hl (i j : I) : read v s (loweredE i j) = read v s (p i j) := by
    simp [v, loweredE, read_total, read_mul, metric, delta]
  change read v s kinetic = _
  simp only [kinetic, pairE, read_mul, read_minus, read_total, hd, hl, one_mul]
  by_cases h : s = x
  · simp [v, metric, delta, kick, h, ← Finset.mul_sum, ha, pair]
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp [v, kick, h]

theorem motion (x : Cell n) (a : Vec ℝ) (ha : ∑ i, a i = 0) (t : ℝ) :
    (grid n kinetic).eval (line (diagStep n) (axis x a true) t) =
      (count n)⁻¹ * (t^2 * pair a a) := by
  simp [grid, Block.eval_scale, Block.eval_collect, expanded, motion_site x _ a ha]

private theorem line_add (z v : Raw n) (a b : ℝ) :
    line (line z v b) v a = line z v (a+b) := by
  funext i
  simp only [line]
  ring

theorem momentum_hessian (x : Cell n) (a : Vec ℝ) (ha : ∑ i, a i = 0) :
    (traced (axis x a true) (traced (axis x a true) (grid n kinetic))).eval (diagStep n) =
      (count n)⁻¹ * (2 * pair a a) := by
  apply traced_mixed
  intro u v
  have h : (grid n kinetic).eval (diagStep n) = 0 := by
    simpa [start] using motion x a ha 0
  rw [line_add, motion x a ha, motion x a ha, motion x a ha, h]
  ring

theorem metric_hessian (x : Cell n) (a : Vec ℝ) :
    (traced (axis x a false) (traced (axis x a false) (grid n kinetic))).eval (diagStep n) = 0 := by
  apply traced_mixed
  intro u v
  have h : (grid n kinetic).eval (diagStep n) = 0 := by
    simpa [start] using rest x a 0
  rw [line_add, rest, rest, rest, h]
  ring

#print axioms axis
#print axioms pair
#print axioms motion
#print axioms momentum_hessian
#print axioms metric_hessian

end ADM.Split.FlatPair.Kin
