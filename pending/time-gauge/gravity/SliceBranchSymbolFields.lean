import SliceBranchSymbolBase
import TorusRateInverse

/-! # The three metric, inverse and extrinsic curvature readings -/
noncomputable section
namespace ADM.Slice.Branch.Geometry
open Set Filter Quantum
open Quantum.AntiWick.Infinite (AllMode)
open Quantum.AntiWick.Infinite.Packet (Labels)
open Quantum.Motion (Launch label)
open Quantum.TorusAtlas (Atlas Gauge Ball)
open Quantum.TorusAtlas.Clip (Window compact compactSet mem_compactSet compact_subset domain_iff)
open Quantum.Osgood (Detector shearX shearP shearX_canonical shearP_canonical)
open TorusSpace (eval)
open Fiber (clipped clipped_mem clipped_eq clipped_continuous)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {s c a p p₁ p₂ T ε T₁ ε₁ T₂ ε₂ t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ γ₁ γ₂ : ℝ → TorusAtlas.State}

open TorusSpace (R)
open Quantum.TorusAtlas.Local (JointAt)
open Quantum.TorusAtlas

private def atPoint (u : Atlas s c) (F : TorusAtlas.State → R)
    (h : ∀ d, Ball s u.t d → JointAt d F) (x : X) : Reading u where
  value d := eval x (F d)
  cont d hd := (h d hd x).continuousAt.comp (f:=fun y : TorusAtlas.State => (y,x))
    (continuousAt_id.prodMk_nhds continuousAt_const)

/-- Covariant spatial entry. -/
def spatial (u : Atlas s c) (x : X) (i k : I) : Reading u :=
  atPoint u (fun d => u.q d i k) (fun _ hd y => u.analytic_q hd y i k) x

/-- Inverse of the induced metric. It will be identified with the actual
index-raising operation of the hypersurface constraint bracket. -/
def inverse (u : Atlas s c) (x : X) (i k : I) : Reading u :=
  atPoint u (fun d => (g (u.z d)).b i k) (by
    intro d hd
    have hq : Local.TensorRegular d u.z (fun _ => metric.q) :=
      fun l m => Local.coordinate l m (fun y => u.analytic_q hd y l m)
    have hw : JointAt d (fun y => (g (u.z y)).w) := u.analytic_w hd
    have hb := Local.inverse_regular hq (Local.volume (Local.det_regular hq) hw).1
    simpa only [read_b] using (hb i k).read) x

/-- Extrinsic curvature from the unshifted ADM momentum, with the signed
normal convention of Spacetime.Leaf.K. No lapse or shift enters. -/
def second (u : Atlas s c) (d : TorusAtlas.State) : Tensor R :=
  let L := act (u.W d).P (u.q d)
  act (u.q d) ((g (u.z d)).w • (L - (half R * diag L) • (ADM.delta : Tensor R)))

theorem second_eq (b : Gauge u) (d : TorusAtlas.State) :
    second u d = (Spacetime.leaf b d).K := rfl

private theorem sum_joint {d : TorusAtlas.State} {F : TorusAtlas.State → I → R}
    (h : ∀ i, JointAt d (fun y => F y i)) : JointAt d (fun y => ∑ i, F y i) := by
  simp only [I,Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem second_joint {d : TorusAtlas.State} (hd : Ball s u.t d) (i k : I) :
    JointAt d (fun y => second u y i k) := by
  have hq (l m : I) : JointAt d (fun y => u.q y l m) := fun x => u.analytic_q hd x l m
  have hP (l m : I) : JointAt d (fun y => (u.W y).P l m) := fun x => u.analytic_W hd x l m
  have hw : JointAt d (fun y => (g (u.z y)).w) := u.analytic_w hd
  have hL (l m : I) : JointAt d (fun y => act (u.W y).P (u.q y) l m) :=
    sum_joint (fun n => (hP l n).mul (hq n m))
  have hh : JointAt d (fun _ => half R) := by
    intro x
    change AnalyticAt ℝ (fun _ => (1/2:ℝ)) (d,x)
    exact analyticAt_const
  have hδ (l m : I) : JointAt d (fun _ => (ADM.delta : Tensor R) l m) := by
    unfold ADM.delta
    split <;> first | exact JointAt.one | exact JointAt.zero
  exact sum_joint (fun n => (hq i n).mul (hw.mul
    ((hL n k).sub ((hh.mul (sum_joint fun l => hL l l)).mul (hδ n k)))))

def extrinsic (u : Atlas s c) (x : X) (i k : I) : Reading u :=
  atPoint u (fun d => second u d i k) (fun _ hd => second_joint hd i k) x

/-- Spatial positions and inverse entries obey the exact nonlinear identity
on every input of the common readout, prior to quantization. -/
theorem inverse_spatial (u : Atlas s c) (x : X) (i k : I) (d : TorusAtlas.State) :
    (∑ l, (inverse u x i l).value d * (spatial u x l k).value d) =
      if i = k then 1 else 0 := by
  have he := congrArg (eval x) (congrFun (congrFun (g (u.z d)).inverse i) k)
  simpa [act,spatial,inverse,atPoint,TorusAtlas.Atlas.q,ADM.delta,apply_ite] using he

#print axioms inverse_spatial
#print axioms second_eq
#print axioms second_joint
#print axioms extrinsic
end ADM.Slice.Branch.Geometry
