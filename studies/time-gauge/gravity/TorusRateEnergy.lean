import TorusRatePhysical
import TorusRateRicci

/-! # The Einstein scalar constraint, including the volume momentum shift -/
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

open TorusModuli.Hamilton.Force (physical localState)

theorem energy_regular {P : State → Tensor R} (hp : ∀ s, Sym (P s)) (c : ℝ) (p : Coupling)
    (hq : TensorRegular a z (fun _ => metric.q))
    (hb : TensorRegular a z (fun _ => metric.b))
    (hw : Regular a z (fun _ => metric.w))
    (hv : Regular a z (fun _ => metric.v))
    (hπ : TensorRegular a z (fun s => physical c (P s))) :
    Regular a z (fun s => metric.energy (localState c (P s) (hp s)) p) := by
  have hk := (hπ.pair (hq.both hπ)).sub ((Regular.real p.lam).mul ((hq.pair hπ).pow 2))
  have hr := hb.pair (ricci_regular (connection hq hb))
  have hφ : TensorRegular a z (fun _ => outer (grad region.space (0:L))
      (grad region.space (0:L))) :=
    fun i j => (Regular.zero.d i).mul (Regular.zero.d j)
  exact ((hw.mul hk).add
    (hv.mul (((Regular.two.mul (Regular.real p.Λ)).add Regular.zero).sub hr))).add
    ((Regular.real (1/2)).mul ((((Regular.real p.A).mul hw).mul (Regular.zero.pow 2)).add
      (((Regular.real p.B).mul hv).mul (hb.pair hφ))))

#print axioms energy_regular

end ADM.Quantum.TorusAtlas.Local
