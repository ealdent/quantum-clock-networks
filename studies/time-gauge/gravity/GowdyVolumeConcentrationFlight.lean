import GowdyVolumeConcentrationJoint

/-! # The two readout profiles translate, and the floor is a lower bound on propagation -/
noncomputable section
namespace ADM.Gowdy.VolumeConcentration
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set VolumeProp VolumeInfluence VolumePhase
open scoped InnerProductSpace ComplexConjugate
variable {s t h : ℝ}

open VolumeSharp VolumeKernel VolumeGraph VolumeTrial
open Weyl (phase)
variable {N m : ℕ → ℕ} {δ η : ℕ → ℝ} {hbar : ℝ}
  [∀ i, NeZero (N i)] [∀ i, NeZero (m i)]

variable {φ : ℕ → ℕ} {F : Plane → ℝ} {K : Kernel} {f g d : ℝ → ℝ}
  (w : Coherent N m δ η hbar φ F K f g d)
include w

theorem Coherent.zero : d 0 = 0 := by
  have ht : Tendsto (fun n => impulse (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar 0)
      atTop (𝓝 0) := by
    simp only [impulse,action_zero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (w.pointwise 0) ht

theorem Coherent.continuous : Continuous d := by
  exact w.uniform.continuous (Eventually.of_forall fun _ => action_continuous _ _ _)

theorem Coherent.shift (a b c : ℝ) :
    F (b,c+flight a b (d b-d a)) = F (a,c) :=
  w.compared.observed.windows.shift (w.pure.shift a b)
    (VolumeLimit.volume_dist w.compared.observed.law.controls (cost_pos _ _).le a)
    (VolumeLimit.volume_dist w.compared.observed.law.controls (cost_pos _ _).le b) c

theorem Coherent.after_cut (a b c : ℝ) :
    VolumeCompared.translated F f (b,c+flight a b ((d b-f b)-(d a-f a))) =
      VolumeCompared.translated F f (a,c) := by
  change F (b,c+flight a b ((d b-f b)-(d a-f a))+f b) = F (a,c+f a)
  rw [← w.shift a b (c+f a)]
  congr 2
  unfold flight
  ring

theorem Coherent.excess : Monotone (fun t => d t - f t) := by
  intro a b hab
  change d a - f a ≤ d b - f b
  by_contra! hn
  have hp : 0 < f b - f a - (d b - d a) := by linarith
  obtain ⟨c,hc⟩ := VolumeLimit.proper_shift
    (VolumeLimit.volume_dist w.compared.observed.law.controls (cost_pos _ _).le a) hp
  have hu := w.compared.integrated_cone hab (c - (f b - f a - (d b - d a)))
  rw [show c - (f b - f a - (d b - d a)) + 3/4*(b-a) + (f b - f a) =
    c + flight a b (d b-d a) by unfold flight; ring,w.shift] at hu
  exact hc.not_ge hu

theorem Coherent.strict : StrictMono d := by
  intro a b hab
  have hd : d a - f a ≤ d b - f b := w.excess hab.le
  linarith [w.compared.floor.strict hab]

#print axioms Coherent.zero
#print axioms Coherent.continuous
#print axioms Coherent.shift
#print axioms Coherent.after_cut
#print axioms Coherent.excess
#print axioms Coherent.strict

end ADM.Gowdy.VolumeConcentration
