import SplitFlatKin
import SplitFlatExit

/-! # Momentum reflection at the flat lattice background -/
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


private def reflect (v : Raw n) : Raw n := fun a => if a.2.2 then -v a else v a

private theorem fixed (n : ℕ) : reflect (diagStep n) = diagStep n := by
  funext a
  cases h : a.2.2 <;> simp [reflect, diagStep, h]

private theorem reflected (z : Raw n) (s : Cell n) : read (reflect z) s kinetic = read z s kinetic := by
  have hq (i j : I) : read (reflect z) s (q i j) = read z s (q i j) := by
    simp [q, symField, read_mul, read_add, read_half, read_letter, reflect]
  have hp (i j : I) : read (reflect z) s (p i j) = -read z s (p i j) := by
    simp [read_p, momentumAt, reflect]
    ring
  have hl (i j : I) : read (reflect z) s (loweredE i j) = -read z s (loweredE i j) := by
    simp [loweredE, read_total, read_mul, hq, hp, sum_neg_distrib]
  simp only [kinetic, deltaE, pairE, read_minus, read_mul, read_add, read_total, read_half, hq,
    hp, hl, mul_neg, neg_mul, sum_neg_distrib, neg_neg]

private def parity (e : ℝ) (P : Chart n Slot) : Prop :=
  ∀ z, P.eval (reflect z) = e * P.eval z

private theorem even (n : ℕ) : parity 1 (grid n kinetic) := by
  intro z
  have h (u : Raw n) (s : Cell n) : (expand n kinetic s).eval u = read u s kinetic :=
    eval_expand u _ s
  simp only [grid, Block.eval_scale, Block.eval_collect, h, reflected, one_mul]

private theorem start (z v : Raw n) : line z v 0 = z := by
  funext a
  simp [line]

private theorem parity.deriv {e : ℝ} {P : Chart n Slot} (h : parity e P)
    (v : Raw n) (c : ℝ) (hv : ∀ z t, line (reflect z) v t = reflect (line z v (c*t))) :
    parity (e*c) (traced v P) := by
  intro z
  have ha := at_line (reflect z) v P 0
  rw [start] at ha
  simp only [hv, h _] at ha
  have hb := ((at_line z v P (c*0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_mul c)).const_mul e
  simp only [Function.comp_def, mul_zero, start, mul_one] at hb
  exact (ha.unique hb).trans (by ring)

private theorem mom (x : Cell n) (a : Vec ℝ) (z : Raw n) (t : ℝ) :
    line (reflect z) (axis x a true) t =
      reflect (line z (axis x a true) (-1 * t)) := by
  funext i
  cases h : i.2.2 <;> simp [line, reflect, axis, h]
  split <;> ring

private theorem pos (x : Cell n) (a : Vec ℝ) (z : Raw n) (t : ℝ) :
    line (reflect z) (axis x a false) t =
      reflect (line z (axis x a false) (1 * t)) := by
  funext i
  cases h : i.2.2 <;> simp [line, reflect, axis, h]

theorem mixed_momentum (x : Cell n) (a : Vec ℝ) :
    (traced (axis x a false) (traced (axis x a true) (grid n kinetic))).eval (diagStep n) = 0 ∧
    (traced (axis x a true) (traced (axis x a false) (grid n kinetic))).eval (diagStep n) = 0 := by
  have h := ((even n).deriv _ _ (mom x a)).deriv _ _ (pos x a) (diagStep n)
  have k := ((even n).deriv _ _ (pos x a)).deriv _ _ (mom x a) (diagStep n)
  rw [fixed] at h k
  constructor <;> linarith

#print axioms mixed_momentum

end ADM.Split.FlatPair.Kin
