import SplitShiftFlow

/-! Finite signed combinations of directed nodal shifts. -/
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

/-- Indices of different terms may name the same displacement. -/
def kernel (S : Finset ι) (w : ι → ℝ) (o : ι → Near) (X : Vec R) : E :=
  Expr.total fun i : S => .mul (.coeff (algebraMap ℝ R (w i))) (directed (o i) X)

def DK (S : Finset ι) (w : ι → ℝ) (o : ι → Near) (X : Vec R) : SplitLimit.Tree Slot :=
  .leaf (kernel S w o X)

def Normalized (S : Finset ι) (w : ι → ℝ) : Prop := (∑ i ∈ S, w i) = 1

theorem kernel_grid (z : Raw n) (S : Finset ι) (w : ι → ℝ) (o : ι → Near) (X : Vec R) :
    (kernel S w o X).grid n z = ∑ i ∈ S, w i * (directed (o i) X).grid n z := by
  change mean n (fun x => Repeat.read z x (kernel S w o X)) =
    ∑ i ∈ S, w i * mean n (fun x => Repeat.read z x (directed (o i) X))
  have he (c : ℝ) (x : Cell n) : Repeat.read z x (.coeff (algebraMap ℝ R c)) = c := rfl
  have hh : (fun x => Repeat.read z x (kernel S w o X)) =
      ∑ i ∈ S, w i • (fun x => Repeat.read z x (directed (o i) X)) := by
    funext x
    simp only [kernel, Repeat.read_total, Repeat.read_mul, he, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_coe_sort S (fun i => w i * Repeat.read z x (directed (o i) X))
  rw [hh, map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

#print axioms kernel
#print axioms DK
#print axioms Normalized
#print axioms kernel_grid

end ADM.Split.AllKernel
