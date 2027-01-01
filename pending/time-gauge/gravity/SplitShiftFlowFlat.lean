import SplitShiftFlowBase

/-! At the identity metric the momentum derivative does not depend on the offset. -/
noncomputable section
namespace ADM.Split.ShiftFlow
open SplitLimit TorusSpace Finset SplitADM Repeat EvenNode
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {z : Raw n}

theorem blend_grid (z : Raw n) (r : ℝ) (X : Vec R) :
    (blend r X).grid n z = r * (directed eight X).grid n z +
      (1-r) * (directed backward X).grid n z := by
  have he (c : ℝ) (x : Cell n) : read z x (.coeff (algebraMap ℝ R c)) = c := rfl
  change mean n (fun x => read z x (blend r X)) =
    r * mean n (fun x => read z x (directed eight X)) +
      (1-r) * mean n (fun x => read z x (directed backward X))
  simp only [blend, read_add, read_mul, he, mean_eq, sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem projection (z : Raw n) (X : Vec R) (x : Cell n) :
    (∑ i, ∑ j, momentumAt z x i j * strain n X i j x) =
      ∑ a : Slot, z (x, a, true) * strain n X a.1 a.2 x := by
  rw [Fintype.sum_prod_type]
  have hs : (∑ i, ∑ j, z (x, (j,i), true) * strain n X i j x) =
      ∑ i, ∑ j, z (x, (i,j), true) * strain n X i j x := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [strain_sym n X j i]
  simp only [momentumAt, mul_assoc, add_mul, ← Finset.mul_sum, sum_add_distrib, hs]
  ring

theorem directed_site (hz : AxialData.Flat z) (o : Near) (X : Vec R) (x : Cell n) :
    read z x (directed o X) = ∑ a : Slot, z (x, a, true) * strain n X a.1 a.2 x := by
  have hq (i j : I) : read z x (movedBy o i j) = delta i j := by
    unfold AxialData.Flat at hz
    simp only [movedBy, symField, read_mul, read_half, read_add, read_move, read_letter, hz,
      delta_sym j i]
    ring
  have hd (k i j : I) : read z x (movedDBy o k i j) = 0 := by
    unfold AxialData.Flat at hz
    simp only [movedDBy, symField, read_mul, read_add, read_move, read_diff, read_letter,
      hz, sub_self, mul_zero, add_zero]
  have hc (i k : I) : read z x (.step (.diff i r1) (.coeff (X k))) =
      gridDiff n i r1 (sample n (X k)) x := rfl
  rw [← projection]
  simp only [directed, pairE, read_total, read_mul, read_add, read_p, hq, hd, hc,
    mul_zero, zero_add]
  simp [delta, strain, sum_add_distrib]

theorem directed_grid (hz : AxialData.Flat z) (o : Near) (X : Vec R) :
    (directed o X).grid n z =
      mean n (fun x => ∑ a : Slot, z (x, a, true) * strain n X a.1 a.2 x) :=
  congrArg (mean n) (funext (directed_site hz o X))

theorem flat_grid (hz : AxialData.Flat z) (r : ℝ) (X : Vec R) :
    (blend r X).grid n z = (NodeShift.spatial X).grid n z := by
  rw [blend_grid, ← forward_eq, directed_grid hz, directed_grid hz]
  ring

theorem momentum_line (hz : AxialData.Flat z) (r : ℝ) (X : Vec R) (s : Cell n)
    (a : Slot) (t : ℝ) :
    (blend r X).grid n (fun b => z b + t * (if b = (s,a,true) then 1 else 0)) =
      (blend r X).grid n z + t * ((count n)⁻¹ * strain n X a.1 a.2 s) := by
  let y : Raw n := fun b => z b + t * (if b = (s,a,true) then 1 else 0)
  have hy : AxialData.Flat y := by
    intro x i j
    simp [y, hz x]
  rw [flat_grid hy, flat_grid hz, ← forward_eq, directed_grid hy, directed_grid hz]
  have step (x : Cell n) :
      (∑ c : Slot, y (x, c, true) * strain n X c.1 c.2 x) =
        (∑ c : Slot, z (x, c, true) * strain n X c.1 c.2 x) +
          (if x = s then t * strain n X a.1 a.2 s else 0) := by
    by_cases hx : x = s <;> simp [y, hx, add_mul, sum_add_distrib]
  simp only [mean_eq, step, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  ring

theorem momentum (hz : AxialData.Flat z) (r : ℝ) (X : Vec R) (s : Cell n) (a : Slot) :
    count n * coord ((blend r X).grid n) (s,a,true) z = strain n X a.1 a.2 s := by
  have hd : HasDerivAt (fun t : ℝ => (blend r X).grid n
      (fun b => z b + t * (if b = (s,a,true) then 1 else 0)))
      ((count n)⁻¹ * strain n X a.1 a.2 s) 0 := by
    simp only [momentum_line hz]
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const
      ((count n)⁻¹ * strain n X a.1 a.2 s)).const_add ((blend r X).grid n z))
  rw [coord, hd.deriv, mul_inv_cancel_left₀ (count_pos n).ne']

#print axioms blend_grid
#print axioms directed_site
#print axioms directed_grid
#print axioms flat_grid
#print axioms momentum_line
#print axioms momentum

end ADM.Split.ShiftFlow
