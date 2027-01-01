import SplitCrossKernel
import SplitPointDD

/-! # One-solution rigidity for every signed longitudinal displacement kernel -/
noncomputable section
namespace ADM.Split.CrossTest
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat EvenNode TransverseShift
open Dispersion (Axial)
open AxialData
open ShiftFlow (vary)
variable {n : ℕ} {u v : R} {a f w : Cell n → ℝ}

open AllKernel (kernel DK Normalized)
variable {ι : Type} {S : Finset ι} {b : ι → ℝ} {o : ι → Near}

open PointDD (origin localShift)

theorem congruent (X : Vec R) (p q : Near) (hp : rot n (p.steps n) = rot n (q.steps n)) :
    (directed p X).grid n = (directed q X).grid n := by
  funext z
  change mean n (fun x => read z x (directed p X)) = mean n (fun x => read z x (directed q X))
  apply congrArg (mean n)
  funext x
  simp only [directed,pairE,read_total,read_mul,read_add,movedBy,movedDBy,
    symField,read_move,hp]

def along (x : Cell n) : Cell n := fun i => if i = 0 then x 0 else 0

theorem axial_functional (ho : Parallel n S o) (hr : Reproduce n S b o) (g : Cell n → ℝ) :
    ∑ i ∈ S, b i * g (rot n ((o i).steps n)) = g 0 := by
  have h : Axial (g ∘ along) := by
    intro x y e
    exact congrArg g (by funext i; simp only [along,e])
  have he := hr _ h
  rw [Function.comp_apply,show along (0 : Cell n) = 0 by ext i; simp [along]] at he
  refine Eq.trans (sum_congr rfl fun i hi => ?_) he
  have eq : along (rot n ((o i).steps n)) = rot n ((o i).steps n) := by
    ext j
    unfold along
    split
    · subst j; rfl
    · next hj => exact (ho i hi j hj).symm
  rw [Function.comp_apply,eq]

theorem collapse (ho : Parallel n S o) (hr : Reproduce n S b o) (X : Vec R) :
    (kernel S b o X).grid n = (localShift X).grid n := by
  funext z
  rw [AllKernel.kernel_grid]
  let g := fun x : Cell n => (directed (Near.fixed (lift n x)) X).grid n z
  have hv (p : Near) : g (rot n (p.steps n)) = (directed p X).grid n z :=
    congrFun (congruent X _ _ (rot_lift n _)) z
  have ho' : rot n (origin.steps n) = 0 := by
    simpa only [zero_add] using PointDD.origin_site (0 : Cell n)
  have h0 := hv origin
  rw [ho'] at h0
  exact (sum_congr rfl (fun i _ => congrArg (b i * ·) (hv (o i)).symm)).trans
    ((axial_functional ho hr g).trans h0)

/-- The value of the entire shift generator is forced on *all* configurations
by spatial preservation at one particular exact solution. -/
theorem classify (hn : 20 ≤ n) (hb : Normalized S b) (ho : Parallel n S o) :
    (∀ X Y : Vec R, poisson ((kernel S b o X).grid n) ((kernel S b o Y).grid n)
      (slice n) = 0) ↔ ∀ X : Vec R, (kernel S b o X).grid n = (localShift X).grid n := by
  constructor
  · intro h
    exact collapse ho ((reproduce_iff hn hb ho).mp (fun _ _ => h _ _))
  · intro h X Y
    rw [h X,h Y]
    exact PointDD.dd _ (spike_axial n) (fun _ _ _ => rfl) _ _ _

#print axioms congruent
#print axioms axial_functional
#print axioms collapse
#print axioms classify

end ADM.Split.CrossTest
