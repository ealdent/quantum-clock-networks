import TorusMotionBase

/-! # Squared norms and component bounds for the torus motion estimates

The average is normalized. Each squared norm is the sum of the squared
norms of its components, with both derivative indices retained in `J`. -/
noncomputable section
namespace ADM.Quantum.Motion
open TorusSpace Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

theorem L_nonneg (f : R) : 0 ≤ L f := Real.sqrt_nonneg _
theorem W_nonneg (v : Vec R) : 0 ≤ W v := Real.sqrt_nonneg _
theorem M_nonneg (A : Tensor R) : 0 ≤ M A := Real.sqrt_nonneg _
theorem G_nonneg (A : Tensor R) : 0 ≤ G A := Real.sqrt_nonneg _
theorem J_nonneg (A : Tensor R) : 0 ≤ J A := Real.sqrt_nonneg _

theorem L_sq (f : R) : L f ^ 2 = avg (f * f) := by
  apply Real.sq_sqrt
  rw [← sq]
  exact KernelTrace.avg_sq_nonneg f

theorem W_sq (v : Vec R) : W v ^ 2 = avg (dot v v) := by
  apply Real.sq_sqrt
  rw [dot, map_sum]
  exact sum_nonneg fun i _ => (L_sq (v i)) ▸ sq_nonneg (L (v i))

theorem M_sq (A : Tensor R) : M A ^ 2 = avg (pair A A) :=
  Real.sq_sqrt (LatticeGauge.normSq A)

theorem G_sq (A : Tensor R) : G A ^ 2 = TorusStaticCurv.energy A :=
  Real.sq_sqrt (TorusStaticCurv.energy_nonneg A)

theorem J_sq (A : Tensor R) : J A ^ 2 = ∑ i, ∑ j,
    avg (pair (dT chart i (dT chart j A)) (dT chart i (dT chart j A))) :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => LatticeGauge.normSq _)

theorem W_sq_sum (v : Vec R) : W v ^ 2 = ∑ i, L (v i) ^ 2 := by
  simp only [W_sq, dot, map_sum, L_sq]

theorem M_sq_sum (A : Tensor R) : M A ^ 2 = ∑ i, W (A i) ^ 2 := by
  simp only [M_sq, pair, map_sum, W_sq, dot]

theorem G_sq_sum (A : Tensor R) : G A ^ 2 = ∑ i, M (dT chart i A) ^ 2 := by
  simp only [G_sq, TorusStaticCurv.energy_pair, M_sq]

theorem J_sq_sum (A : Tensor R) : J A ^ 2 = ∑ j, G (dT chart j A) ^ 2 := by
  simp only [J_sq, G_sq, TorusStaticCurv.energy_pair]
  exact sum_comm

private theorem component_le {a : I → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (e : b ^ 2 = ∑ i, a i ^ 2) (i : I) : a i ≤ b := by
  apply le_of_sq_le_sq _ hb
  rw [e]
  exact single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem L_vec (v : Vec R) (i : I) : L (v i) ≤ W v :=
  component_le (W_nonneg v) (W_sq_sum v) i

theorem W_row (A : Tensor R) (i : I) : W (A i) ≤ M A :=
  component_le (M_nonneg A) (M_sq_sum A) i

theorem L_tensor (A : Tensor R) (i j : I) : L (A i j) ≤ M A :=
  (L_vec (A i) j).trans (W_row A i)

theorem L_d (f : R) (i : I) : L (chart.d i f) ≤ W (grad chart f) :=
  L_vec (grad chart f) i

theorem M_d (A : Tensor R) (i : I) : M (dT chart i A) ≤ G A :=
  component_le (G_nonneg A) (G_sq_sum A) i

theorem G_d (A : Tensor R) (i : I) : G (dT chart i A) ≤ J A :=
  component_le (J_nonneg A) (J_sq_sum A) i

theorem M_dd (A : Tensor R) (i j : I) : M (dT chart i (dT chart j A)) ≤ J A :=
  (M_d (dT chart j A) i).trans (G_d A j)

#print axioms L_nonneg
#print axioms W_nonneg
#print axioms M_nonneg
#print axioms G_nonneg
#print axioms J_nonneg
#print axioms L_sq
#print axioms W_sq
#print axioms M_sq
#print axioms G_sq
#print axioms J_sq
#print axioms W_sq_sum
#print axioms M_sq_sum
#print axioms G_sq_sum
#print axioms J_sq_sum
#print axioms L_vec
#print axioms W_row
#print axioms L_tensor
#print axioms L_d
#print axioms M_d
#print axioms G_d
#print axioms M_dd

end ADM.Quantum.Motion
