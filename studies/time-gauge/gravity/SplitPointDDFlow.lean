import SplitPointDDBase

/-! Metric and momentum variations of the unshifted generator. -/
noncomputable section
namespace ADM.Split.PointDD
open SplitLimit TorusSpace Finset SplitADM Repeat EvenNode ShiftFlow
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {z : Raw n}

theorem momentum (hz : AxialData.Flat z) (X : Vec R) (x : Cell n) (a : Slot) :
    count n * coord ((localShift X).grid n) (x,a,true) z = strain n X a.1 a.2 x := by
  have he (t : ℝ) : (localShift X).grid n
      (fun b => z b + t * (if b = (x,a,true) then 1 else 0)) =
      (blend 1 X).grid n (fun b => z b + t * (if b = (x,a,true) then 1 else 0)) := by
    have h : AxialData.Flat (n := n) (fun b => z b + t * (if b = (x,a,true) then 1 else 0)) := by
      intro y i j
      simp [hz y]
    rw [flat_grid h, ShiftFlow.flat_grid h]
  rw [← ShiftFlow.momentum hz 1 X x a]
  simp only [coord, he]

theorem metric (z : Raw n) (X Y : Vec R) :
    HasDerivAt (fun t => (localShift X).grid n
      (line z (metricDir (fun a => strain n Y a.1 a.2)) t))
      ((localShift X).grid n (vary z Y)) 0 := by
  simp only [localShift, directed_line, vary_eq]
  simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const
    ((directed origin X).grid n (withMetric z (fun a => strain n Y a.1 a.2)))).const_add
      ((directed origin X).grid n z))

theorem bracket (hz : AxialData.Flat z) (X Y : Vec R) :
    poisson ((localShift X).grid n) ((localShift Y).grid n) z =
      (localShift X).grid n (vary z Y) - (localShift Y).grid n (vary z X) :=
  poisson_deriv _ _ z (fun a => strain n X a.1 a.2) (fun a => strain n Y a.1 a.2) _ _
    (momentum hz X) (momentum hz Y) (metric z X Y) (metric z Y X)

theorem diff_apply (i : I) (f : Cell n → ℝ) (x : Cell n) :
    gridDiff n i r1 f x = (2 * r1.h n)⁻¹ *
      (f (x + rot n (arm i r1 n)) - f (x + rot n (-arm i r1 n))) := rfl

theorem metric_read (z : Raw n) (Y : Vec R) (x : Cell n) (i j : I) :
    read (vary z Y) x (movedBy origin i j) = strain n Y i j x := by
  simp only [movedBy, symField, read_mul, read_half, read_add, read_move, read_letter,
    origin_site, vary_metric, strain_sym n Y j i]
  ring

theorem derivative_read (z : Raw n) (Y : Vec R) (x : Cell n) (k i j : I) :
    read (vary z Y) x (movedDBy origin k i j) = gridDiff n k r1 (strain n Y i j) x := by
  simp only [movedDBy, symField, read_mul, read_half, read_add, read_move, read_diff,
    read_letter, origin_site, vary_metric, strain_sym n Y j i, diff_apply]
  ring

def response (z : Raw n) (X Y : Vec R) (i j k : I) : Cell n → ℝ :=
  (fun x => momentumAt z x i j) *
    (sample n (X k) * gridDiff n k r1 (strain n Y i j) +
      strain n Y k j * gridDiff n i r1 (sample n (X k)) +
      strain n Y i k * gridDiff n j r1 (sample n (X k)))

theorem vary_grid (z : Raw n) (X Y : Vec R) :
    (localShift X).grid n (vary z Y) = ∑ i, ∑ j, ∑ k, mean n (response z X Y i j k) := by
  have hd (i k : I) (x : Cell n) : read (vary z Y) x (.step (.diff i r1) (.coeff (X k))) =
      gridDiff n i r1 (sample n (X k)) x := rfl
  change mean n (fun x => read (vary z Y) x (localShift X)) = _
  simp only [← map_sum]
  apply congrArg (mean n)
  funext x
  simp only [localShift, directed, pairE, read_total, read_mul, read_add, read_p, vary_momentum,
    metric_read, derivative_read, hd, read_coeff, response, Finset.sum_apply, Pi.mul_apply,
    Pi.add_apply, Finset.mul_sum, sample]

#print axioms momentum
#print axioms metric
#print axioms bracket
#print axioms diff_apply
#print axioms metric_read
#print axioms derivative_read
#print axioms response
#print axioms vary_grid

end ADM.Split.PointDD
