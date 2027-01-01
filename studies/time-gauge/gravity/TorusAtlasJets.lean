import TorusAtlasUniform
import TorusAtlasFields
import TorusAtlasAnalytic

/-! # Analytic cutoff convergence in operator norm
Every order, uniformly on compact subsets. For fields the derivative is
joint in the input and spatial point, including mixed derivatives.
-/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

variable (u : Atlas s c)

theorem Atlas.H_jets {K : Set State} (hk : IsCompact K) (hd : ∀ d ∈ K, Ball s u.t d) :
    Jets K cutoff u.H :=
  pullback (f:=u.hw) hk weaken cutoff operator_limit
    (fun _ hx => u.analytic_hw (hd _ hx).relaxed)

theorem Atlas.analytic_H (hd : Ball s u.t d) : AnalyticAt ℝ u.H d :=
  (u.analytic_hw hd.relaxed).comp (weaken.analyticAt d)

def read (F : Mat State) (i j : I) (p : State × Point) := eval p.2 (F p.1 i j)

def spatialCut (S : Finset Site) := carry (cutoff S)

theorem field_jets {K : Set (State × Point)} (hk : IsCompact K)
    {f : State × Point → ℝ} (hf : ∀ p ∈ K, AnalyticAt ℝ f (weaken p.1,p.2)) :
    Jets K spatialCut (f ∘ (carry weaken)) :=
  pullback (f:=f) hk (carry weaken) spatialCut joint_limit hf

variable {K : Set (State × Point)}

theorem Atlas.q_jets (hk : IsCompact K) (hd : ∀ y ∈ K, Ball s u.t y.1) (i j : I) :
    Jets K spatialCut (read u.q i j) :=
  field_jets (f:=read u.qw i j) hk fun y hy => u.analytic_qw (hd _ hy).relaxed y.2 i j

theorem Atlas.P_jets (hk : IsCompact K) (hd : ∀ y ∈ K, Ball s u.t y.1) (i j : I) :
    Jets K spatialCut (read u.P i j) :=
  field_jets (f:=read u.pw i j) hk fun y hy => u.analytic_pw (hd _ hy).relaxed y.2 i j

theorem Atlas.W_jets (hk : IsCompact K) (hd : ∀ y ∈ K, Ball s u.t y.1) (i j : I) :
    Jets K spatialCut (read (fun d => (u.W d).P) i j) :=
  field_jets (f:=read u.πw i j) hk fun y hy => u.analytic_πw (hd _ hy).relaxed y.2 i j

theorem Atlas.Z_jets (hk : IsCompact K) (hd : ∀ y ∈ K, Ball s u.t y.1) (i j : I) :
    Jets K spatialCut (read u.Z i j) :=
  field_jets (f:=read u.zw i j) hk fun y hy => u.analytic_zw (hd _ hy).relaxed y.2 i j

#print axioms Atlas.H_jets
#print axioms Atlas.q_jets
#print axioms Atlas.P_jets
#print axioms Atlas.W_jets
end ADM.Quantum.TorusAtlas
