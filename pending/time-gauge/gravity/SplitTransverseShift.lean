import SplitTransverseShiftBase
import SplitShiftFlowFlat

/-! Read the translated metric strain against diagonal momentum. -/
noncomputable section
namespace ADM.Split.TransverseShift
open SplitLimit TorusSpace Finset SplitADM Repeat EvenNode
open ShiftFlow (strain vary)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {n : ℕ}

private theorem read_moved (z : Raw n) (o : Near) (Y : Vec R) (x : Cell n) (i j : I) :
    read (vary z Y) x (movedBy o i j) =
      SplitLimit.shift n (o.steps n) (strain n Y i j) x := by
  change _ = strain n Y i j (x + rot n (o.steps n))
  simp only [movedBy, symField, read_mul, read_half, read_add, read_move, read_letter,
    ShiftFlow.vary_metric, ShiftFlow.strain_sym n Y j i]
  ring

private theorem read_movedD (z : Raw n) (o : Near) (Y : Vec R) (x : Cell n)
    (k i j : I) :
    read (vary z Y) x (movedDBy o k i j) =
      SplitLimit.shift n (o.steps n) (gridDiff n k r1 (strain n Y i j)) x := by
  have hd (a b : I) (s : Cell n) :
      read (vary z Y) s (.step (.diff k r1) (.field ((a,b), false))) =
        gridDiff n k r1 (strain n Y a b) s := rfl
  change _ = gridDiff n k r1 (strain n Y i j) (x + rot n (o.steps n))
  simp only [movedDBy, symField, read_mul, read_half, read_add, read_move, hd,
    ShiftFlow.strain_sym n Y j i]
  ring

private theorem sample_zero (n : ℕ) : sample n (0 : R) = 0 :=
  funext fun x => map_zero (eval (node n x))

private theorem diagonal_read (z : Raw n) (x : Cell n)
    (hz : ∀ i j, i ≠ j → momentumAt z x i j = 0) (o : Near) (u v : R) :
    read (vary z (cross v)) x (directed o (cross u)) =
      ∑ i, momentumAt z x i i *
        (sample n u x * SplitLimit.shift n (o.steps n) (gridDiff n 1 r1
            (strain n (cross v) i i)) x +
         SplitLimit.shift n (o.steps n) (strain n (cross v) 1 i) x *
            gridDiff n i r1 (sample n u) x +
         SplitLimit.shift n (o.steps n) (strain n (cross v) i 1) x *
            gridDiff n i r1 (sample n u) x) := by
  have hc (i k : I) : read (vary z (cross v)) x (.step (.diff i r1) (.coeff (cross u k))) =
      gridDiff n i r1 (sample n (cross u k)) x := rfl
  have hs (k : I) : read (vary z (cross v)) x (.coeff (cross u k)) =
      sample n (cross u k) x := rfl
  simp only [directed, pairE, read_total, read_mul, read_add, read_p,
    ShiftFlow.vary_momentum, read_moved, read_movedD, hc, hs]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · refine congrArg (momentumAt z x i i * ·) ?_
    rw [sum_eq_single_of_mem (1:I) (mem_univ _)]
    · rfl
    · intro j _ hj
      simp [cross, hj, sample_zero]
  intro j _ hj
  rw [hz i j hj.symm, zero_mul]

theorem diagonal_site (z : Raw n) (x : Cell n)
    (hz : ∀ i j, i ≠ j → momentumAt z x i j = 0) (o : Near) (u v : R)
    (hv : gridDiff n 2 r1 (sample n v) = 0) :
    read (vary z (cross v)) x (directed o (cross u)) =
      density z o (sample n u) (sample n v) x := by
  rw [diagonal_read z x hz o u v]
  simp +decide [Fin.sum_univ_three, strain, cross, sample_zero, hv, density]
  ring

theorem diagonal_data (p : ℝ) (a : Cell n → ℝ) (t : ℝ) (x : Cell n)
    (i j : I) (h : i ≠ j) :
    momentumAt (AxialData.data p a 0 t) x i j = 0 := by
  rw [AxialData.momentumAt_data]
  fin_cases i <;> fin_cases j <;> simp_all [AxialData.tensor]

theorem directed_grid (p : ℝ) (a : Cell n → ℝ) (t : ℝ) (o : Near) (u v : R)
    (hv : gridDiff n 2 r1 (sample n v) = 0) :
    (directed o (cross u)).grid n (vary (AxialData.data p a 0 t) (cross v)) =
      mean n (density (AxialData.data p a 0 t) o (sample n u) (sample n v)) :=
  congrArg (mean n) (funext fun x => diagonal_site _ x (diagonal_data p a t x) o u v hv)

theorem blend_grid (p : ℝ) (a : Cell n → ℝ) (t r : ℝ) (u v : R)
    (hv : gridDiff n 2 r1 (sample n v) = 0) :
    (blend r (cross u)).grid n (vary (AxialData.data p a 0 t) (cross v)) =
      r * mean n (density (AxialData.data p a 0 t) eight (sample n u) (sample n v)) +
      (1-r) * mean n (density (AxialData.data p a 0 t) backward (sample n u) (sample n v)) := by
  rw [ShiftFlow.blend_grid, directed_grid p a t eight u v hv,
    directed_grid p a t backward u v hv]

#print axioms diagonal_site
#print axioms diagonal_data
#print axioms directed_grid
#print axioms blend_grid

end ADM.Split.TransverseShift
