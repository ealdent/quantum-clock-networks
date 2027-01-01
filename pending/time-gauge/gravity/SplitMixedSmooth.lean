import SplitMixedDichotomy
import SplitPointChain
import SplitAxialVacuum

/-! # One fixed cosine gravity profile and a fixed sine lapse on the unshifted grid -/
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

open PointChain (A F J)

def smoothCase (n : ℕ) := data 1 (A n) 0 1

theorem shape_long : Longitudinal (cs 0) := by
  intro x y h
  rw [cs_eval,cs_eval,h]

theorem smooth_passes (n : ℕ) :
    OnGrid (smoothCase n) ∧ (∀ X, (localShift X).grid n (smoothCase n) = 0) ∧
    ∀ X Y, poisson ((localShift X).grid n) ((localShift Y).grid n) (smoothCase n) = 0 := by
  have ha : Axial (A n) := shape_long.grid _
  exact ⟨onGrid one_ne_zero ha (fun _ _ _ => rfl) _,
    PointDD.local_zero 1 ha (fun _ _ _ => rfl) _,PointDD.dd 1 ha (fun _ _ _ => rfl) _⟩

theorem mixed_smooth (n : ℕ) :
    poisson ((localShift e0).grid n) ((normal F).grid n) (smoothCase n) = J n ∧
    poisson ((localShift e0).grid n) ((Laplace.normalEdge F).grid n) (smoothCase n) = J n := by
  rw [KernelMove.local_grid]
  exact ⟨centered (point_dual n) (A n) _,edge (point_dual n) (A n) _⟩

def smoothSignal (n : ℕ) (d : ℝ) (e : E) :=
  Grid.gram 1 (Semi.Test.D d (Semi.raw [.leaf (localShift e0)] d (smoothCase n))
    (Semi.raw [.leaf e] d (smoothCase n)) 1)

theorem quantum_smooth {d : ℝ} (hd : d ≠ 0) (n : ℕ) :
    smoothSignal n d (normal F) = (J n : ℂ) ∧
    smoothSignal n d (Laplace.normalEdge F) = (J n : ℂ) := by
  simp only [smoothSignal,DisplacedOdd.local_pair _ hd _ _ rfl,(mixed_smooth n).1,(mixed_smooth n).2,
    and_self]

theorem smooth_force {d : ℝ} (hd : d ≠ 0) (hn : 20 ≤ n) :
    0 < (smoothSignal n d (normal F)).re ∧
    0 < (smoothSignal n d (Laplace.normalEdge F)).re := by
  rw [(quantum_smooth hd n).1,(quantum_smooth hd n).2,Complex.ofReal_re,and_self]
  exact PointChain.positive n hn

theorem smooth_limit (d : ℕ → ℝ) (hd : ∀ j, d j ≠ 0) :
    Tendsto (fun j => (smoothSignal j (d j) (normal F)).re / mesh j ^ 2) atTop (𝓝 (1/2)) ∧
    Tendsto (fun j => (smoothSignal j (d j) (Laplace.normalEdge F)).re / mesh j ^ 2)
      atTop (𝓝 (1/2)) := by
  simp only [(quantum_smooth (hd _) _).1,(quantum_smooth (hd _) _).2,Complex.ofReal_re,and_self]
  exact PointChain.limit

#print axioms shape_long
#print axioms smooth_passes
#print axioms mixed_smooth
#print axioms quantum_smooth
#print axioms smooth_force
#print axioms smooth_limit

end ADM.Split.MixTest
