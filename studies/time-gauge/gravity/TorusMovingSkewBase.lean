import TorusMovingFlowJet
import TorusMotionFlowTransport
import TorusOrbitBoundBlockCap

/-! # Wave cancellation and exact shear residual in the clipped bracket -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site)
open TorusAtlas (Atlas Coord weaken shearUnit)
open TorusAtlas.Clip (Window Slots domain domain_iff Plane single)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε B t E J : ℝ} {u : Atlas s c}
  {d z : Input} {γ : ℝ → Input}

namespace Segment

private theorem wave_fst (a : ℝ) (x : Slots) (i : Site) (k : Fin 2) :
    (waveVector a x i k).1 = 0 := by
  let v : Plane := fderiv ℝ (circularClip a) (x.2 i) (planeAxis k)
  change v 0 • (0:TorusModuli.Hom) + v 1 • 0 = 0
  simp

variable (q : Segment u a T ε γ)
include q

/-- Equality holds before summing over spatial frequencies, independently
of which components of the raw coordinates are clipped. -/
theorem skew_wave (w : Window u a) (hd : d ∈ domain s a) (ht : |t| ≤ T) (hs : d.1 = s+t)
    (x p : Slots) (i : Site) :
    let L := energyJet (detector u T ε γ) (weaken d)
    waveDar a x p L (clockJet u d) i = waveDar a x p L (clockJet u (γ t)) i := by
  dsimp only
  refine Finset.sum_congr rfl fun k _ => ?_
  have hx : low (0,waveVector a x i k,0) = 0 := by rw [low,wave_fst]; rfl
  have hp : low (0,0,waveVector a p i k) = 0 := by rw [low,wave_fst]; rfl
  rw [dar,dar,q.wave_jet_at w hd ht hs hx,q.wave_jet_at w hd ht hs hp,clockJet,clockJet]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

private theorem skew_q (w : Window u a) (hd : d ∈ domain s a)
    (ht : |t| ≤ T) (hs : d.1 = s+t) (j : Fin 5) :
    energyJet (detector u T ε γ) (weaken d) (shearQ j) =
      exp (-d.1) * (fderiv ℝ u.H d (shearQ j) - fderiv ℝ u.H (γ t) (shearQ j)) +
        2*qGap d (γ t) j := by
  rw [q.spatial_jet_at w hd ht hs (v:=shearQ j) rfl]
  simp [gapRate,qGap,pGap,shearQ,shearUnit,Pi.single_apply]

private theorem skew_p (w : Window u a) (hd : d ∈ domain s a)
    (ht : |t| ≤ T) (hs : d.1 = s+t) (j : Fin 5) :
    energyJet (detector u T ε γ) (weaken d) (shearP j) =
      exp (-d.1) * (fderiv ℝ u.H d (shearP j) - fderiv ℝ u.H (γ t) (shearP j)) +
        2*pGap d (γ t) j := by
  rw [q.spatial_jet_at w hd ht hs (v:=shearP j) rfl]
  simp [gapRate,qGap,pGap,shearP,shearUnit,Pi.single_apply]

/-- Only the derivative of the added shear penalty survives. -/
theorem skew_shear (w : Window u a) (hd : d ∈ domain s a) (ht : |t| ≤ T) (hs : d.1 = s+t)
    (x p : Slots) (j : Fin 5) :
    let L := energyJet (detector u T ε γ) (weaken d)
    shearDar a x p L (clockJet u d) j - shearDar a x p L (clockJet u (γ t)) j =
      (-4/c)*exp d.1*shearJac a x p j*
        (2*qGap d (γ t) j*L (shearP j) - 2*pGap d (γ t) j*L (shearQ j)) := by
  have hq : ((0,clipSingle a x j,0) : Input) =
      deriv (single a) (x.1 j) • shearQ j := by simp [shearQ,clipSingle]
  have hp : ((0,0,clipSingle a p j) : Input) =
      deriv (single a) (p.1 j) • shearP j := by simp [shearP,clipSingle]
  dsimp only
  rw [shearDar,shearDar,dar,dar,hq,hp]
  simp only [map_smul,smul_eq_mul,q.skew_q w hd ht hs,q.skew_p w hd ht hs,
    clockJet,ContinuousLinearMap.smul_apply,shearJac]
  rw [Real.exp_neg]
  field_simp
  ring

theorem skew_eq (w : Window u a) (hd : d ∈ domain s a) (ht : |t| ≤ T) (hs : d.1 = s+t)
    (x p : Slots) :
    let L := energyJet (detector u T ε γ) (weaken d)
    fullDar a x p L (clockJet u d) - fullDar a x p L (clockJet u (γ t)) =
      ∑ j, (-4/c)*exp d.1*shearJac a x p j*
        (2*qGap d (γ t) j*L (shearP j) - 2*pGap d (γ t) j*L (shearQ j)) := by
  dsimp only
  rw [fullDar,fullDar,funext (q.skew_wave w hd ht hs x p),add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => q.skew_shear w hd ht hs x p j

#print axioms skew_wave
#print axioms skew_shear
#print axioms skew_eq
end Segment
end ADM.Quantum.Motion.Moving
