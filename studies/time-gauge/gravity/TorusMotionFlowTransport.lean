import TorusMotionFlowJet

/-! # Exact cancellation for every wave and reduction to five shear pairs -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open TorusAtlas.Homogeneous (Trajectory)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : TorusAtlas.State} {γ : ℝ → TorusAtlas.State}

open TorusAtlas.Clip (Plane single)
open TorusAtlas.Homogeneous (field)

def shearJac (a : ℝ) (x p : Slots) (j : Fin 5) :=
  deriv (single a) (x.1 j) * deriv (single a) (p.1 j)

/-- Contribution of the moving center, before subtraction. -/
def drift (u : Atlas s c) (d z : TorusAtlas.State) (j : Fin 5) :=
  2 * qGap d z j * clockJet u z (shearP j) - 2 * pGap d z j * clockJet u z (shearQ j)

/-- Pairing one component of the low differential with its canonical
conjugate, including both clip factors and subtracting the moving center. -/
def transportTerm (u : Atlas s c) (d z v y : TorusAtlas.State) (b J : ℝ) :=
  (fderiv ℝ (excess u) d v + 2*b) * (J * clockJet u d y) - 2*b * clockJet u z y

def pairTerm (u : Atlas s c) (d z : TorusAtlas.State) (a : ℝ) (x p : Slots) (j : Fin 5) :=
  transportTerm u d z (shearQ j) (shearP j) (qGap d z j) (shearJac a x p j) -
  transportTerm u d z (shearP j) (shearQ j) (pGap d z j) (shearJac a x p j)

private theorem wave_fst (a : ℝ) (x : Slots) (i : Site) (k : Fin 2) :
    (waveVector a x i k).1 = 0 := by
  let v : Plane := fderiv ℝ (circularClip a) (x.2 i) (planeAxis k)
  change v 0 • (0:TorusModuli.Hom) + v 1 • 0 = 0
  simp

namespace Segment
variable (q : Segment u a T ε γ)
include q

theorem regular (w : Window u a) : RegularError s a (energy u T ε γ) := by
  obtain ⟨B,hB,hc⟩ := clock_rapid w 0
  refine regular_from_box (fun _ hy => q.energy_smooth w hy)
    ⟨|c/4| * B,by positivity,fun d hd i k => ?_⟩
  have hu : summand i ≤ 1 :=
    div_le_self zero_le_one (LatticeAtlas.loss_one (idx i 0))
  have hh (v : TorusAtlas.State) (hv : low v = 0)
      (ht : |clockJet u d v| ≤ summand i * B / siteFreq i ^ 0) :
      |energyJet (energy u T ε γ) (weaken d) v| ≤ |c/4| * B := by
    have he : fderiv ℝ u.H d v = -(c/4) * clockJet u d v := by
      rw [clockJet,ContinuousLinearMap.smul_apply,smul_eq_mul]
      field_simp [u.branch]
    rw [q.wave_jet w hd hv,he,abs_mul,abs_neg]
    rw [pow_zero,div_one] at ht
    exact mul_le_mul_of_nonneg_left (ht.trans (mul_le_of_le_one_left hB hu)) (abs_nonneg _)
  exact ⟨hh _ rfl (hc d hd i k).1,hh _ rfl (hc d hd i k).2⟩

/-- Every summand is zero before summing over modes, for arbitrary
raw labels and either active or inactive radial clips. -/
theorem cancel (w : Window u a) (hd : d ∈ domain s a) (x p : Slots) (i : Site) :
    waveDar a x p (energyJet (energy u T ε γ) (weaken d)) (clockJet u d) i = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  have hx : low (0,waveVector a x i k,0) = 0 := by rw [low,wave_fst]; rfl
  have hp : low (0,0,waveVector a p i k) = 0 := by rw [low,wave_fst]; rfl
  rw [dar,q.wave_jet w hd hx,q.wave_jet w hd hp,clockJet]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem moving_time (w : Window u a) (hd : d ∈ domain s a)
    (ht : |t| ≤ T) (hs : d.1 = s+t) :
    partialTime (energy u T ε γ) (weaken d) =
      fderiv ℝ (excess u) d unitTime - ∑ j, drift u d (γ t) j := by
  have hr : partialTime (energy u T ε γ) (weaken d) =
      energyJet (energy u T ε γ) (weaken d) unitTime := by
    rw [energyJet,ContinuousLinearMap.comp_apply,
      show weaken unitTime = unitTime from weaken_low unitTime]
    rfl
  rw [hr,q.jet w hd,hs,add_sub_cancel_left,(q.agrees ht).eq_of_nhds,(q.ext_rate ht).deriv,
    sub_eq_add_neg,← Finset.sum_neg_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro j _
  have hq : (field u (γ t)).2.1.1 j = clockJet u (γ t) (shearP j) :=
    ((q.solution.rate (q.in_time ht)).shear j).1
  have hp : (field u (γ t)).2.2.1 j = -clockJet u (γ t) (shearQ j) := by
    rw [((q.solution.rate (q.in_time ht)).shear j).2,TorusAtlas.Atlas.force,neg_mul]
    rfl
  simp only [gapRate,unitTime,one_smul,qGap,pGap,Prod.fst_zero,Pi.zero_apply,
    hq,hp,drift]
  ring

theorem pair (w : Window u a) (hd : d ∈ domain s a) (ht : |t| ≤ T) (hs : d.1 = s+t)
    (x p : Slots) (j : Fin 5) :
    shearDar a x p (energyJet (energy u T ε γ) (weaken d)) (clockJet u d) j -
      drift u d (γ t) j = pairTerm u d (γ t) a x p j := by
  have hq : ((0,clipSingle a x j,0) : TorusAtlas.State) =
      deriv (single a) (x.1 j) • shearQ j := by simp [shearQ,clipSingle]
  have hp : ((0,0,clipSingle a p j) : TorusAtlas.State) =
      deriv (single a) (p.1 j) • shearP j := by simp [shearP,clipSingle]
  rw [shearDar,dar,hq,hp]
  simp only [map_smul,smul_eq_mul,q.shear_q w hd ht hs,q.shear_p w hd ht hs,drift,pairTerm,
    transportTerm,shearJac]
  ring

theorem transport (w : Window u a) (hd : d ∈ domain s a)
    (ht : |t| ≤ T) (hs : d.1 = s+t) (x p : Slots) :
    flowError u a (energy u T ε γ) d x p =
      fderiv ℝ (excess u) d unitTime + ∑ j, pairTerm u d (γ t) a x p j := by
  have he := funext (q.cancel w hd x p)
  rw [flowError,fullDar,he,tsum_zero,add_zero,q.moving_time w hd ht hs,sub_add_eq_add_sub,
    add_sub_assoc,← Finset.sum_sub_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => q.pair w hd ht hs x p j)

#print axioms regular
#print axioms cancel
#print axioms transport
end Segment

end ADM.Quantum.Motion
