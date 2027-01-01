import GowdyVolumeNarrowUpper
import GowdyVolumeForceFinite

/-! # A preparation threshold for arbitrarily high initial speed

Choose R before taking the mesh limit. A kinetic cap D would force
more gradient energy than is compatible with the narrowed support.
The resulting lower bound needs no restriction on the ψ mesh. -/
noncomputable section
namespace ADM.Gowdy.VolumeNarrow
open VolumeRotor
open VolumeTrial (product product_support)
open VolumeGraph (fixed spacing spacing_pos spacing_cover diff square square_inner)
open VolumeMoving (physical physicalT physicalV)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 350000
set_option maxRecDepth 3400
open VolumePhase (μ)
open VolumeForce (coefficient coefficient_pos radius radius_pos)

def target (w u D : ℝ) := Real.sqrt (VolumeTrial.cost 0 0 / coefficient w u D) + 1

theorem one_le_target (w u D : ℝ) : 1 ≤ target w u D :=
  le_add_of_nonneg_left (Real.sqrt_nonneg _)

variable {w u D R : ℝ}

theorem target_gap (hw : 0 < w) (hu : 0 < u) (hD : 0 < D) (hR : target w u D ≤ R) :
    VolumeTrial.cost 0 0 / R^2 < coefficient w u D := by
  have hc := coefficient_pos hw hu hD
  have hs : Real.sqrt (VolumeTrial.cost 0 0 / coefficient w u D) < R :=
    (lt_add_one _).trans_le hR
  have hr := (Real.sqrt_nonneg _).trans_lt hs
  have h := pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
  rw [Real.sq_sqrt (div_nonneg (VolumeTrial.cost_pos _ _).le hc.le)] at h
  rw [div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ hc).mp h

variable (N m : ℕ) [NeZero N] [NeZero m] {δ η hbar : ℝ}
local notation "A" => lattice N m δ η hbar
local notation "v" => state N m δ η hbar R

theorem kinetic_lower (hw : 0 < w) (hu : 0 < u) (hD : 0 < D) (hR : target w u D ≤ R)
    (hh : u ≤ |hbar|) (hN : 2 ≤ N) (hδ : 0 < δ)
    (hs : δ ≤ radius w u D) (hspan : w ≤ (m:ℝ)*δ) :
    D * (N:ℝ)^2 < (⟪v,physicalT A v⟫_ℂ).re := by
  by_contra! ht
  have hp : 0 < (N:ℝ)^2 := sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos N))
  have hf := VolumeForce.physical_finite δ η hbar hw hu hD hh hN hδ hs hspan v
  rw [state_norm,one_pow,mul_one,mul_one] at hf
  have he := (potential_bound (N:=N) (m:=m) (δ:=δ) (η:=η) hbar
    ((one_le_target _ _ _).trans hR)).trans_lt
      (mul_lt_mul_of_pos_right (target_gap hw hu hD hR) hp)
  exact he.not_ge (hf ht)

theorem lower (hw : 0 < w) (hu : 0 < u) (hD : 0 < D) (hR : target w u D ≤ R)
    (hh : u ≤ |hbar|) (hN : 2 ≤ N) (hδ : 0 < δ)
    (hs : δ ≤ radius w u D) (hspan : w ≤ (m:ℝ)*δ) :
    D < μ (physical A) v N 0 := by
  have hp : 0 < (N:ℝ)^2 := sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos N))
  rw [μ,VolumeProp.self,lt_div_iff₀ hp,zero_form]
  exact (kinetic_lower N m (η:=η) hw hu hD hR hh hN hδ hs hspan).trans_le
    (le_add_of_nonneg_right (VolumeMoving.physicalV_pos A v))

#print axioms target
#print axioms one_le_target
#print axioms target_gap
#print axioms kinetic_lower
#print axioms lower
end ADM.Gowdy.VolumeNarrow
