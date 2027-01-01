import SplitMixedPoint
import SplitDisplacedOdd

/-! # A single solution tests the spatial and mixed brackets for every axial displacement rule -/
noncomputable section
namespace ADM.Split.MixTest
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat Transport
open Dispersion (Axial)
open AxialData
variable {n : ℕ} {L B : Stencil n} {a : Cell n → ℝ}

open KernelMove (D0)
open PointDD (localShift)
open CrossTest (slice layer)
open AxialLie (axisUnit)

open AllKernel (kernel DK Normalized)
open CrossTest (Parallel measured)
variable {ι : Type} {S : Finset ι} {b : ι → ℝ} {o : ι → Near} {d : ℝ}

/-- Center the lapse on the discrete square-rule defect. -/
def test (n : ℕ) := lapseFor (-D0 n) (CrossTest.spike n)
def mixedValue (n : ℕ) := 2 * mean n (sample n (test n) * defect (-D0 n) (CrossTest.spike n))

theorem detected (hn : 20 ≤ n) : mixedValue n ≠ 0 :=
  mt (self _ _).mp (spike_defect hn)

theorem point_failure (n : ℕ) :
    poisson ((localShift e0).grid n) ((normal (test n)).grid n) (CrossTest.slice n) = mixedValue n ∧
    poisson ((localShift e0).grid n) ((Laplace.normalEdge (test n)).grid n) (CrossTest.slice n) = mixedValue n := by
  rw [KernelMove.local_grid]
  exact ⟨centered (point_dual n) _ _,edge (point_dual n) _ _⟩

theorem dichotomy (hn : 20 ≤ n) (hb : Normalized S b) (ho : Parallel n S o) :
    OnGrid (CrossTest.slice n) ∧ (∀ X, (kernel S b o X).grid n (CrossTest.slice n) = 0) ∧
    ((∃ X Y, poisson ((kernel S b o X).grid n) ((kernel S b o Y).grid n) (CrossTest.slice n) ≠ 0) ∨
     (poisson ((kernel S b o e0).grid n) ((normal (test n)).grid n) (CrossTest.slice n) ≠ 0 ∧
      poisson ((kernel S b o e0).grid n) ((Laplace.normalEdge (test n)).grid n) (CrossTest.slice n) ≠ 0)) := by

  have h := CrossTest.slice_grid hb o n
  refine ⟨h.1,h.2,or_iff_not_imp_left.mpr ?_⟩
  intro hno
  push_neg at hno
  rw [(CrossTest.classify hn hb ho).mp hno e0,(point_failure n).1,(point_failure n).2]
  exact ⟨detected hn,detected hn⟩

def mixed (n : ℕ) (d : ℝ) (e g : E) :=
  Grid.gram 1 (Semi.Test.D d (Semi.raw [.leaf e] d (CrossTest.slice n))
    (Semi.raw [.leaf g] d (CrossTest.slice n)) 1)

/-- Same displaced vector, same scale, same set of candidate generators. -/
theorem quantum_dichotomy (hn : 20 ≤ n) (hd : d ≠ 0) (hb : Normalized S b) (ho : Parallel n S o) :
    ((∃ X Y, measured n S b o d X Y ≠ 0) ∨
     (mixed n d (kernel S b o e0) (normal (test n)) ≠ 0 ∧
      mixed n d (kernel S b o e0) (Laplace.normalEdge (test n)) ≠ 0)) := by
  apply or_iff_not_imp_left.mpr
  intro hno
  push_neg at hno
  have he := (CrossTest.quantum_classify hn hd hb ho).mp hno e0
  simp only [mixed,DisplacedOdd.local_pair _ hd _ _ he,he,(point_failure n).1,(point_failure n).2,
    Ne,Complex.ofReal_eq_zero,and_self]
  exact detected hn

#print axioms detected
#print axioms point_failure
#print axioms dichotomy
#print axioms quantum_dichotomy

end ADM.Split.MixTest
