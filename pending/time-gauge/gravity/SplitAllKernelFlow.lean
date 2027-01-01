import SplitAllKernelBase

/-! Exact finite spatial flow for two independently normalized signed kernels. -/
noncomputable section
namespace ADM.Split.AllKernel
open SplitLimit TorusSpace Finset SplitADM
open Repeat (Raw Cell)
open EvenNode (directed)
open ShiftFlow (strain vary metricDir withMetric)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {ι κ : Type} {n : ℕ}

variable {z : Raw n} {S : Finset ι} {T : Finset κ} {w : ι → ℝ} {b : κ → ℝ}

/-- On the flat slice all directed displacements give the same value. -/
theorem flat_grid (hz : AxialData.Flat z) (hw : Normalized S w) (o : ι → Near) (X : Vec R) :
    (kernel S w o X).grid n z = (NodeShift.spatial X).grid n z := by
  unfold Normalized at hw
  rw [kernel_grid, ← EvenNode.forward_eq]
  simp only [ShiftFlow.directed_grid hz, ← Finset.sum_mul, hw, one_mul]

theorem momentum (hz : AxialData.Flat z) (hw : Normalized S w) (o : ι → Near)
    (X : Vec R) (s : Cell n) (a : Slot) :
    count n * coord ((kernel S w o X).grid n) (s,a,true) z = strain n X a.1 a.2 s := by
  let y (t : ℝ) : Raw n := fun p => z p + t * (if p = (s,a,true) then 1 else 0)
  have hy (t : ℝ) : AxialData.Flat (y t) := by
    intro x i j
    simp [y, hz x]
  have eq : (fun t => (kernel S w o X).grid n (y t)) =
      (fun t => (EvenNode.blend 1 X).grid n (y t)) :=
    funext fun t => (flat_grid (hy t) hw o X).trans (ShiftFlow.flat_grid (hy t) 1 X).symm
  change count n * deriv (fun t => (kernel S w o X).grid n (y t)) 0 = _
  rw [eq]
  exact ShiftFlow.momentum hz 1 X s a

theorem kernel_line (z : Raw n) (S : Finset ι) (w : ι → ℝ) (o : ι → Near)
    (X : Vec R) (h : Slot → Cell n → ℝ) (t : ℝ) :
    (kernel S w o X).grid n (Repeat.line z (metricDir h) t) =
      (kernel S w o X).grid n z + t * (kernel S w o X).grid n (withMetric z h) := by
  simp only [kernel_grid, ShiftFlow.directed_line, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem metric (z : Raw n) (S : Finset ι) (w : ι → ℝ) (o : ι → Near) (X Y : Vec R) :
    HasDerivAt (fun t => (kernel S w o X).grid n
      (Repeat.line z (metricDir (fun a => strain n Y a.1 a.2)) t))
      ((kernel S w o X).grid n (vary z Y)) 0 := by
  simp only [kernel_line, ShiftFlow.vary_eq]
  simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const
    ((kernel S w o X).grid n (withMetric z (fun a => strain n Y a.1 a.2)))).const_add
      ((kernel S w o X).grid n z))

theorem bracket (hz : AxialData.Flat z) (hw : Normalized S w) (hb : Normalized T b)
    (o : ι → Near) (q : κ → Near) (X Y : Vec R) :
    poisson ((kernel S w o X).grid n) ((kernel T b q Y).grid n) z =
      (kernel S w o X).grid n (vary z Y) - (kernel T b q Y).grid n (vary z X) :=
  ShiftFlow.poisson_deriv _ _ z (fun a => strain n X a.1 a.2) (fun a => strain n Y a.1 a.2)
    _ _ (momentum hz hw o X) (momentum hz hb q Y) (metric z S w o X Y) (metric z T b q Y X)

theorem bracket_sum (hz : AxialData.Flat z) (hw : Normalized S w) (hb : Normalized T b)
    (o : ι → Near) (q : κ → Near) (X Y : Vec R) :
    poisson ((kernel S w o X).grid n) ((kernel T b q Y).grid n) z =
      (∑ i ∈ S, w i * (directed (o i) X).grid n (vary z Y)) -
      ∑ j ∈ T, b j * (directed (q j) Y).grid n (vary z X) := by
  rw [bracket hz hw hb, kernel_grid, kernel_grid]

#print axioms flat_grid
#print axioms momentum
#print axioms kernel_line
#print axioms metric
#print axioms bracket
#print axioms bracket_sum

end ADM.Split.AllKernel
