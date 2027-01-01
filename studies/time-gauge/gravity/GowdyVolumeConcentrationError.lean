import GowdyVolumeConcentrationPath

/-! # An explicit error bound for arbitrary signed offsets at the critical scale -/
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

open VolumeGraph VolumeRotor VolumeTrial VolumeVariance VolumeSites
variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ}

open VolumeSharp VolumeKernel
open Weyl (phase)

def impulse (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) : ℝ → ℝ :=
  VolumePhase.action (regulator N m δ η hbar) (state N m δ η hbar) N

theorem energy_le (N m : ℕ) [NeZero N] [NeZero m] (hbar : ℝ) (hδ : 0 < δ) (hη : 0 < η)
    (hh : 0 ≤ h) (ht : t ≤ h) :
    μ (regulator N m δ η hbar) (state N m δ η hbar) N t ≤ ceiling (cost hbar 0) h := by
  have hN := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos N)
  have hv := state_norm N m δ η hbar
  have hw := wave_bound (lattice N m δ η hbar) hh ht (cost_pos hbar 0).le hN le_rfl
    (state N m δ η hbar) hv (state_bound N m hbar 0 hδ hη)
  rw [hv,one_pow,mul_one,mul_comm] at hw
  exact (div_le_iff₀ (by positivity : (0:ℝ) < (N:ℝ)^2)).mpr hw

theorem impulse_abs (N m : ℕ) [NeZero N] [NeZero m] (hbar : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) (t : ℝ) :
    |impulse N m δ η hbar t| ≤ ceiling (cost hbar 0) |t| * |t| :=
  action_bound (regulator N m δ η hbar) (state N m δ η hbar) (s := N) (t := t) fun _ hr => energy_le N m hbar hδ hη (abs_nonneg t)
    (hr.2.trans (max_le (abs_nonneg t) (le_abs_self t)))

theorem local_error (hδ : 0 < δ) (hη : 0 < η) (ht : |t| ≤ h)
    {p q : ℝ} (hp : -(N:ℝ)/2 ≤ p) (hq : -(N:ℝ)/2 ≤ q) :
    let e := Real.sqrt (envelope m δ η hbar h ^ 2 / N)
    let H := ceiling (cost hbar 0) |t|
    ‖sample N m δ η hbar t p q - phase ((q-p) * impulse N m δ η hbar t)‖ ≤
      error N t p e H + error N t q e H := by
  dsimp only
  refine two_offsets (ε := Real.sqrt (envelope m δ η hbar h ^ 2 / N))
    (H := ceiling (cost hbar 0) |t|) (t := t) (regulator N m δ η hbar) (state N m δ η hbar) (Nat.cast_pos.mpr (NeZero.pos _))
    hp hq (state_norm N m δ η hbar) ?_ ?_
  · intro r hr
    refine residual_le (N := N) (m := m) δ η hbar (abs_le.mpr ?_)
    have hv := abs_le.mp ht
    have hh := (abs_nonneg t).trans ht
    exact ⟨(le_min (neg_nonpos.mpr hh) hv.1).trans hr.1,hr.2.trans (max_le hh hv.2)⟩
  · intro r hr
    exact energy_le N m hbar hδ hη (abs_nonneg t)
      (hr.2.trans (max_le (abs_nonneg t) (le_abs_self t)))

#print axioms impulse
#print axioms energy_le
#print axioms impulse_abs
#print axioms local_error

end ADM.Gowdy.VolumeConcentration
