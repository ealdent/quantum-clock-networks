import GowdyVolumeVarianceBound
import GowdyVolumeVarianceLocal
import GowdyVolumeVarianceState

/-! # Variance of an arbitrary operator on the two-field product state

The state is the normalized invariant tent vector, viewed in the
full rotor Hilbert space. Neither the observable nor an individual
site projection needs to preserve the invariant subspace. -/

noncomputable section
namespace ADM.Gowdy.VolumeVariance
open VolumeRotor VolumeGraph VolumeTrial
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200

variable {N m : ℕ} [NeZero N] [NeZero m]
variable (δ η hbar : ℝ)
local notation "v" => Subtype.val (state N m δ η hbar)

theorem Q_norm (i : ZMod N) : ‖Q N m δ η i‖ = 1 := by
  refine (Q_le δ η i).antisymm ?_
  have hh := (Q N m δ η i).le_opNorm (state N m δ η 0).val
  rwa [Q_state,state_unit,mul_one] at hh

theorem vector_variance (A : SiteOp N m) :
    ‖A v - ⟪v,A v⟫_ℂ • v‖^2 ≤
      ∑ i, ‖(Q N m δ η i * A - A * Q N m δ η i) v‖^2 :=
  vector_bound (Q N m δ η) (Q_sa δ η) (Q_idem δ η) (Q_commute δ η)
    (Q_state δ η hbar) (state_unit N m δ η hbar) (joint_range δ η hbar) A

theorem variance (A : SiteOp N m) :
    ‖A v - ⟪v,A v⟫_ℂ • v‖^2 ≤
      ∑ i, ‖Q N m δ η i * A - A * Q N m δ η i‖^2 :=
  operator_bound (Q N m δ η) (Q_sa δ η) (Q_idem δ η) (Q_commute δ η)
    (Q_state δ η hbar) (state_unit N m δ η hbar) (joint_range δ η hbar) A

theorem variance_uniform (A : SiteOp N m) {C : ℝ}
    (hc : ∀ i, ‖Q N m δ η i * A - A * Q N m δ η i‖ ≤ C) :
    ‖A v - ⟪v,A v⟫_ℂ • v‖^2 ≤ (N:ℝ) * C^2 := by
  refine (variance δ η hbar A).trans ?_
  calc
    _ ≤ ∑ _ : ZMod N, C^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hc i) 2
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]

theorem variance_intensive (A : SiteOp N m) {C : ℝ}
    (hc : ∀ i, ‖Q N m δ η i * A - A * Q N m δ η i‖ ≤ C / N) :
    ‖A v - ⟪v,A v⟫_ℂ • v‖^2 ≤ C^2 / N := by
  refine (variance_uniform δ η hbar A hc).trans_eq ?_
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp

#print axioms Q_norm
#print axioms vector_variance
#print axioms variance
#print axioms variance_uniform
#print axioms variance_intensive

end ADM.Gowdy.VolumeVariance
