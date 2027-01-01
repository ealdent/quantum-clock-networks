import TorusHomogeneousADM
import TorusForceParts

/-! # Restoring the unshifted physical momentum on an actual spacetime -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeLift LatticeReduced
open LatticeAtlas (Free Sequence coefficient site)
open TorusModuli (Hom Input)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

open TorusMetric
open TorusModuli.Hamilton (motion)
open TorusModuli.Hamilton.Force (normalPart correction rate_parts local_jet fixedScalar
  matJet_of_smooth)
open EinsteinKinetic (MatJet)
variable {γ : ℝ → State} {τ : ℝ} {b : Gauge u}

private theorem jets {P : ℝ → Tensor R} {A : Tensor R}
    (hs : ∀ i j x, ContDiffAt ℝ ∞ (fun y : ℝ × Point => eval y.2 (P y.1 i j)) (τ,x))
    (hd : ∀ i j x, HasDerivAt (fun r => eval x (P r i j)) (eval x (A i j)) τ) :
    MatJet (fun t => P (τ+t)) A := by
  refine matJet_of_smooth ?_ ?_
  · intro i j x
    let l := fun y : ℝ × Point => (τ+y.1,y.2)
    have h : ContDiffAt ℝ ∞ (fun y : ℝ × Point => eval y.2 (P y.1 i j)) (l (0,x)) := by
      simpa only [l,add_zero] using hs i j x
    have e := h.comp (0,x) (show ContDiffAt ℝ ∞ l (0,x) by unfold l; fun_prop)
    exact e
  · intro i j x
    have h : HasDerivAt (fun r => eval x (P r i j)) (eval x (A i j)) (τ+0) := by
      simpa using hd i j x
    simpa only [Function.comp_def,mul_one] using h.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add τ)

private theorem shift_back {f : ℝ → ℝ} {a : ℝ}
    (h : HasDerivAt (fun t => f (τ+t)) a 0) : HasDerivAt f a τ := by
  have he : HasDerivAt (fun t => f (τ+t)) a (τ-τ) := by rwa [sub_self]
  simpa only [Function.comp_def,add_sub_cancel,mul_one] using
    he.comp (h := fun y => y-τ) τ ((hasDerivAt_id' τ).sub_const τ)

private theorem true_jet (c : ℝ) {z : ℝ → Q} {P : ℝ → Tensor R} (hs : ∀ t, Sym (P t))
    {A T : Tensor R} (hq : MatJet (fun t => (g (z t)).q) A) (hp : MatJet P T) :
    MatJet (fun t => (initial (z t) c (P t) (hs t)).P) (correction c (z 0) A + T) := by
  intro i j
  have e (t : ℝ) : region.read (fixedScalar z t) (region.momenta metric.v (some (i,j))) =
      (volumeCovector (z t) 1).1 i j :=
    congrFun (metric_volume_mom (fixedScalar z t)) (some (i,j))
  have h := ((local_jet hq (region.momenta metric.v (some (i,j)))).smul c).add (hp i j)
  simp only [e] at h
  exact h

/-- Undo the canonical volume-gradient shift of the momentum. -/
def physicalRate (b : Gauge u) (d : State) : Tensor R :=
  correction c (u.z d) (motion (u.z d) (b.N d) (b.shift d) (u.W d).P) +
    normalForce u d (b.N d) (b.shift d)

namespace ADMAt

variable (h : ADMAt b γ τ)
include h

theorem physical_jet :
    MatJet (fun t => (u.W (γ (τ+t))).P) (physicalRate b (γ τ)) := by
  have hq := jets (P := fun t => u.q (γ t)) h.regular.metric h.metric
  have hp := jets (P := fun t => u.P (γ t)) h.regular.shifted h.momentum
  have hπ := true_jet c (z := fun t => u.z (γ (τ+t))) (P := fun t => u.P (γ (τ+t)))
    (fun t => u.sym _) hq hp
  simp only [add_zero] at hπ
  exact hπ

theorem physical_momentum (i j : I) (x : Point) :
    HasDerivAt (fun t => eval x ((u.W (γ t)).P i j))
      (eval x (physicalRate b (γ τ) i j)) τ :=
  shift_back ((h.physical_jet i j).base.pointwise x)

/-- Weak ADM momentum equation, with the metric variation of the true normal
Hamiltonian at fixed physical momentum and the Lie transport contribution.
The test is any smooth symmetric tensor, with no transversality restriction. -/
theorem physical_balance {A : Tensor R} (ha : Sym A) :
    HasDerivAt (fun t => avg (pair (u.W (γ t)).P A))
      (-normalPart (g (u.z (γ τ))) (u.W (γ τ)) (minimal (3*c^2/16)) (b.N (γ τ)) A +
        avg (pair (ADM.momentumRate chart (b.shift (γ τ)) (u.W (γ τ)).P) A)) τ := by
  have hπ := (pair_jet h.physical_jet (MatJet.const A)).base.average
  simp only [pair_zero,add_zero] at hπ
  have he := rate_parts c (u.z (γ τ)) (u.P (γ τ)) (u.sym _) (b.N (γ τ)) (b.shift (γ τ)) ha
  have he' : avg (pair (physicalRate b (γ τ)) A) =
      -normalPart (g (u.z (γ τ))) (u.W (γ τ)) (minimal (3*c^2/16)) (b.N (γ τ)) A +
        avg (pair (ADM.momentumRate chart (b.shift (γ τ)) (u.W (γ τ)).P) A) := by
    rw [physicalRate,add_pair,map_add,normalForce,he]
    exact add_sub_cancel _ _
  rw [he'] at hπ
  exact shift_back hπ

end ADMAt

#print axioms ADMAt.physical_momentum
#print axioms ADMAt.physical_balance

end ADM.Quantum.TorusAtlas.Homogeneous
