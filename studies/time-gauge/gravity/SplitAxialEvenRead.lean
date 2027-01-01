import SplitAxialKernel
import SplitShiftFlowBase

/-! # Each directed shift evaluated on a longitudinal metric variation -/
noncomputable section
namespace ADM.Split.AxialLie
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

open Dispersion (Axial)
open NodeShift (spatial)
open EvenNode (directed movedBy movedDBy backward blend)
open ShiftFlow (strain vary)
variable {n : ℕ} {z : Raw n} {u v : R} {c : ℝ}

private theorem gradient_long (hu : Axial (sample n u)) (i j : I) :
    gridDiff n i r1 (sample n (long u j)) =
      if i = 0 ∧ j = 0 then gridDiff n 0 r1 (sample n u) else 0 := by
  by_cases hj : j = 0
  · subst j
    by_cases hi : i = 0
    · subst i
      rw [if_pos ⟨rfl, rfl⟩]
      rfl
    rw [if_neg (fun h => hi h.1)]
    exact funext (hu.off r1 hi)
  have he : sample n (long u j) = 0 := by
    funext x
    simp [long, hj, sample]
  rw [he, map_zero, if_neg (fun h => hj h.2)]

theorem strain_long (hu : Axial (sample n u)) (i j : I) :
    strain n (long u) i j =
      if i = 0 ∧ j = 0 then (2 : ℝ) • gridDiff n 0 r1 (sample n u) else 0 := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [strain, gradient_long hu, hi, hj, two_smul]

private theorem moved_vary (z : Raw n) (o : Near) (X : Vec R) (x : Cell n) (i j : I) :
    read (vary z X) x (movedBy o i j) = strain n X i j (x + rot n (o.steps n)) := by
  simp only [movedBy, symField, read_mul, read_half, read_add, read_move, read_letter,
    ShiftFlow.vary_metric, ShiftFlow.strain_sym n X j i]
  ring

private theorem movedD_vary (z : Raw n) (o : Near) (X : Vec R) (x : Cell n) (k i j : I) :
    read (vary z X) x (movedDBy o k i j) =
      gridDiff n k r1 (strain n X i j) (x + rot n (o.steps n)) := by
  change _ = FlatPair.difference r1 k (strain n X i j) (x + rot n (o.steps n))
  simp only [movedDBy, symField, read_mul, read_half, read_add, read_move, read_diff,
    read_letter, ShiftFlow.vary_metric, ShiftFlow.strain_sym n X j i, FlatPair.difference]
  ring

theorem directed_vary_read (z : Raw n) (o : Near)
    (hu : Axial (sample n u)) (hv : Axial (sample n v)) (x : Cell n) :
    read (vary z (long v)) x (directed o (long u)) =
      momentumAt z x 0 0 *
        (sample n u x * gridDiff n 0 r1 ((2 : ℝ) • gridDiff n 0 r1 (sample n v))
          (x + rot n (o.steps n)) +
          2 * gridDiff n 0 r1 (sample n u) x *
            (2 * gridDiff n 0 r1 (sample n v) (x + rot n (o.steps n)))) := by
  have h (k : I) : eval (node n x) (long u k) = if k = 0 then sample n u x else 0 := by
    by_cases hk : k = 0 <;> simp [long, hk, sample]
  have hg (i k : I) :
      read (vary z (long v)) x (.step (.diff i r1) (.coeff (long u k))) =
        gridDiff n i r1 (sample n (long u k)) x := rfl
  simp only [directed, pairE, read_total, read_mul, read_add, read_p, read_coeff, h, hg,
    gradient_long hu, moved_vary, movedD_vary, strain_long hv, ShiftFlow.vary_momentum]
  simp +decide [Fin.sum_univ_three]
  left
  ring

#print axioms strain_long
#print axioms directed_vary_read

end ADM.Split.AxialLie
