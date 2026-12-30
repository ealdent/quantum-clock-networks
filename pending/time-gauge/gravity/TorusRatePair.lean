import TorusRateRing

/-! # Analytic Euler derivatives under contraction -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Local
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TorusModuli.Hamilton.Force (density)
open LatticeLift LatticeReduced
open LatticeChart (Mat Family Cost Mcost)
open LatticeAtlas (Free)
open TorusLapse (Bounded lapse)
open TorusMetric
open TorusModuli.Hamilton (motion motion_eq)
open EinsteinKinetic (T size scaled_q size_mul size_cancel lie_size T_scale T_scaleR)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {a : State} {z : State → Q} {u v : State → R} {f g : State → L}

def TensorRegular (a : State) (z : State → Q) (A : State → Tensor L) : Prop :=
  ∀ i j, Regular a z (fun s => A s i j)

variable {A B : State → Tensor L}

theorem TensorRegular.pair (hA : TensorRegular a z A) (hB : TensorRegular a z B) :
    Regular a z (fun s => ADM.pair (A s) (B s)) := by
  unfold ADM.pair
  apply Regular.sum
  intro i
  apply Regular.sum
  intro j
  exact (hA i j).mul (hB i j)

theorem TensorRegular.both (hA : TensorRegular a z A) (hB : TensorRegular a z B) :
    TensorRegular a z (fun s => ADM.both (A s) (B s)) := by
  intro i j
  unfold ADM.both
  apply Regular.sum
  intro k
  apply (hA i k).mul
  apply Regular.sum
  intro l
  exact (hA j l).mul (hB k l)

#print axioms TensorRegular.pair
#print axioms TensorRegular.both

end ADM.Quantum.TorusAtlas.Local
