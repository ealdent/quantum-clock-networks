import GowdyVolumePhysicalEmbed

/-! # Full scale evolution entangles the cyclic invariant wave -/
noncomputable section
namespace ADM.Gowdy.VolumePhysical
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeGraph VolumeRotor
open ArealFourier (tensor fourier tensor_induction tensor_ae fourier_tensor)
open VolumeCrossing
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {N : ℕ} [NeZero N] (A : Lattice N E)

variable {m : ℕ} [NeZero m] {η : ℝ} (δ hbar : ℝ)
local notation "D" => regulator N m δ η hbar
local notation "v" => ready N m δ η hbar

theorem linear_phase (B : Model E) (a t : ℝ) (x : Kin E) :
    ∀ᵐ k : ℝ, ((history B).U a t x) k =
      Weyl.phase ((3:ℝ)/4*(t-a)*k) • ((dynamics B).U a t x) k := by
  filter_upwards [total_ae B a t x,dynamics_ae B a t x] with k h₁ h₂
  rw [h₂]
  exact h₁

theorem entanglement (hN : 2 ≤ N) (hm : 3 ≤ m) (hη : 0 < η)
    (a : ℝ) {f : Weyl.H} (hf : f ≠ 0) :
    ∀ᶠ t in 𝓝[≠] a, ¬ VolumeRotor.Product ((history D).U a t (tensor f v)) := by
  have he : Entangles D v := ready_entangles hN hm hη δ hbar
  filter_upwards [he a hf] with t ht
  exact ht.2 (fun k => Weyl.phase ((3:ℝ)/4*(t-a)*k)) _
    (Eventually.of_forall fun _ => Weyl.phase_norm _) (linear_phase D a t _)

theorem entanglement_rate (hN : 2 ≤ N) (hm : 3 ≤ m) (hη : 0 < η)
    (a : ℝ) {f : Weyl.H} (hf : f ≠ 0) :
    Rate f a (spread D a v) (fun t => (history D).U a t (tensor f v)) := by
  refine ready_phased_rate δ hbar a hN hm hη hf ?_
  intro t
  filter_upwards [linear_phase D a t (tensor f v)] with k hk
  exact ⟨_,Weyl.phase_norm _,hk⟩

theorem orientation_gap (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ)
    (s : Bool) (c b : ℝ) :
    let B := regulator N m δ η hbar
    let D₀ := VolumeCrossing.effect B s c (measurableSet_Iic (a := b))
    ∃ x : Kin (fixed (lattice N m δ η hbar)), ‖x‖ = 1 ∧ orientation s x = x ∧
      (1 / Real.pi)^2 ≤ (⟪x,D₀ x - D₀ (D₀ x)⟫_ℂ).re := by
  letI : Nontrivial (fixed (lattice N m δ η hbar)) := ⟨_,_,ready_ne N m δ η hbar⟩
  exact threshold_gap (regulator N m δ η hbar) s c b

#print axioms linear_phase
#print axioms entanglement
#print axioms entanglement_rate
#print axioms orientation_gap

end ADM.Gowdy.VolumePhysical
