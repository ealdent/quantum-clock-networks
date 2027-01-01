import GowdyVolumeSizeNear

/-! # Unique spatial limits at a fixed field grid, with quantitative error -/
noncomputable section
namespace ADM.Gowdy.VolumeSize
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open VolumeJoined VolumeSeam VolumeAdditive
open VolumeRotor VolumeTrial VolumeConcentration VolumePhase
variable (m : ℕ) [NeZero m] (δ η hbar : ℝ)
local notation "O" => original m δ η hbar
local notation "M" => shifted m δ η hbar
local notation "v" n => state n m δ η hbar
local notation "A" n => regulator n m δ η hbar
local notation "B" n => VolumeMoving.physical (lattice n m δ η hbar)

variable {t h : ℝ} (n : ℕ) [NeZero n]

theorem energy_errors (ht : |t| ≤ h) :
    |μ (A n) (v n) n t - limit O t| ≤ VolumeSeam.bound m δ η hbar h / n ∧
    |μ (B n) (v n) n t - limit M t| ≤ movingBound m δ η hbar h / n := by
  rw [← intensive,← movingIntensive]
  exact ⟨(near m δ η hbar).error n ht,(movingNear m δ η hbar).error n ht⟩

theorem errors (ht : |t| ≤ h) :
    |impulse n m δ η hbar t - VolumeAdditive.action O t| ≤
        |t| * VolumeSeam.bound m δ η hbar h / n ∧
    |movingImpulse n m δ η hbar t - VolumeAdditive.action M t| ≤
        |t| * movingBound m δ η hbar h / n := by
  rw [← finite,← movingFinite]
  exact ⟨(near m δ η hbar).action_error n ht,(movingNear m δ η hbar).action_error n ht⟩

variable {ι : Type*} {u : Filter ι} {N : ι → ℕ} [∀ i, NeZero (N i)]

theorem energy_limits (hN : Tendsto N u atTop) :
    TendstoLocallyUniformly (fun i => μ (A (N i)) (v (N i)) (N i)) (limit O) u ∧
    TendstoLocallyUniformly (fun i => μ (B (N i)) (v (N i)) (N i)) (limit M) u := by
  have h₁ := (near m δ η hbar).locally hN
  have h₂ := (movingNear m δ η hbar).locally hN
  simp only [original,shifted,intensive,movingIntensive] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem limits (hN : Tendsto N u atTop) :
    TendstoLocallyUniformly (fun i => impulse (N i) m δ η hbar) (VolumeAdditive.action O) u ∧
    TendstoLocallyUniformly (fun i => movingImpulse (N i) m δ η hbar) (VolumeAdditive.action M) u := by
  have h₁ := (near m δ η hbar).action_locally hN
  have h₂ := (movingNear m δ η hbar).action_locally hN
  simp only [finite,movingFinite] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem deriv_limits (hN : Tendsto N u atTop) :
    TendstoLocallyUniformly (fun i => deriv (impulse (N i) m δ η hbar))
      (deriv (VolumeAdditive.action O)) u ∧
    TendstoLocallyUniformly (fun i => deriv (movingImpulse (N i) m δ η hbar))
      (deriv (VolumeAdditive.action M)) u := by
  have h₁ := (near m δ η hbar).deriv_locally hN
  have h₂ := (movingNear m δ η hbar).deriv_locally hN
  simp only [finite,movingFinite] at h₁ h₂
  exact ⟨h₁,h₂⟩

#print axioms energy_errors
#print axioms errors
#print axioms energy_limits
#print axioms limits
#print axioms deriv_limits

end ADM.Gowdy.VolumeSize
