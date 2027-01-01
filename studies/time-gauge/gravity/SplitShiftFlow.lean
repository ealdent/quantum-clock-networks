import SplitShiftFlowFlat
import SplitShiftFlowDerivative

/-! Each directed stencil is linear in the metric at fixed momentum. -/
noncomputable section
namespace ADM.Split.ShiftFlow
open SplitLimit TorusSpace Finset SplitADM Repeat EvenNode
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {z : Raw n}

/-- Replace the raw metric componentwise, leaving all momentum components fixed. -/
def withMetric (z : Raw n) (h : Slot → Cell n → ℝ) : Raw n := fun b =>
  if b.2.2 then z b else h b.2.1 b.1

theorem vary_eq (z : Raw n) (X : Vec R) :
    vary z X = withMetric z (fun a => strain n X a.1 a.2) := rfl

theorem directed_line_read (z : Raw n) (o : Near) (X : Vec R)
    (h : Slot → Cell n → ℝ) (t : ℝ) (x : Cell n) :
    read (line z (metricDir h) t) x (directed o X) =
      read z x (directed o X) + t * read (withMetric z h) x (directed o X) := by
  let y := line z (metricDir h) t
  let v := withMetric z h
  have hm (i j : I) : read y x (movedBy o i j) =
      read z x (movedBy o i j) + t * read v x (movedBy o i j) := by
    simp only [movedBy, symField, read_mul, read_half, read_add, read_move, read_letter,
      y, line, metricDir, v, withMetric, Bool.false_eq_true, ↓reduceIte]
    ring
  have hd (k i j : I) : read y x (movedDBy o k i j) =
      read z x (movedDBy o k i j) + t * read v x (movedDBy o k i j) := by
    simp only [movedDBy, symField, read_mul, read_half, read_add, read_move, read_diff,
      read_letter, y, line, metricDir, v, withMetric, Bool.false_eq_true, ↓reduceIte]
    ring
  have hp (i j : I) : momentumAt y x i j = momentumAt z x i j := by
    simp [momentumAt, y, line, metricDir]
  have hv (i j : I) : momentumAt v x i j = momentumAt z x i j := rfl
  have hc (w : Raw n) (i k : I) : read w x (.step (.diff i r1) (.coeff (X k))) =
      gridDiff n i r1 (sample n (X k)) x := rfl
  change read y x (directed o X) = read z x (directed o X) + t * read v x (directed o X)
  simp only [directed, pairE, read_total, read_mul, read_add, read_p, read_coeff, hm, hd,
    hp, hv, hc, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem directed_line (z : Raw n) (o : Near) (X : Vec R)
    (h : Slot → Cell n → ℝ) (t : ℝ) :
    (directed o X).grid n (line z (metricDir h) t) =
      (directed o X).grid n z + t * (directed o X).grid n (withMetric z h) := by
  change mean n (fun x => read (line z (metricDir h) t) x (directed o X)) =
    mean n (fun x => read z x (directed o X)) +
      t * mean n (fun x => read (withMetric z h) x (directed o X))
  simp only [directed_line_read, mean_eq, sum_add_distrib, ← Finset.mul_sum]
  ring

theorem blend_line (z : Raw n) (r : ℝ) (X : Vec R)
    (h : Slot → Cell n → ℝ) (t : ℝ) :
    (blend r X).grid n (line z (metricDir h) t) =
      (blend r X).grid n z + t * (blend r X).grid n (withMetric z h) := by
  simp only [blend_grid, directed_line]
  ring

theorem metric (z : Raw n) (r : ℝ) (X Y : Vec R) :
    HasDerivAt (fun t => (blend r X).grid n
      (line z (metricDir (fun a => strain n Y a.1 a.2)) t))
      ((blend r X).grid n (vary z Y)) 0 := by
  simp only [blend_line, vary_eq]
  simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const
    ((blend r X).grid n (withMetric z (fun a => strain n Y a.1 a.2)))).const_add
      ((blend r X).grid n z))

/-- The two displacement weights are independent. -/
theorem bracket (hz : AxialData.Flat z) (r s : ℝ) (X Y : Vec R) :
    poisson ((blend r X).grid n) ((blend s Y).grid n) z =
      (blend r X).grid n (vary z Y) - (blend s Y).grid n (vary z X) :=
  poisson_deriv _ _ z (fun a => strain n X a.1 a.2) (fun a => strain n Y a.1 a.2) _ _
    (momentum hz r X) (momentum hz s Y) (metric z r X Y) (metric z s Y X)

#print axioms withMetric
#print axioms vary_eq
#print axioms directed_line_read
#print axioms directed_line
#print axioms blend_line
#print axioms metric
#print axioms bracket
end ADM.Split.ShiftFlow
