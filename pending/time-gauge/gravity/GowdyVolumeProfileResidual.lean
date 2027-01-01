import GowdyVolumeStrongBudget

/-! # Tent preparation independent of the field mesh

The probe at each site uses the tent widths. The other six site
generators use the physical spacings. At different sites this probe
commutes with all six generators, whatever the widths are. -/
noncomputable section
namespace ADM.Gowdy.VolumeProfile
open Filter Set VolumeProp VolumePhase
open VolumeGraph VolumeRotor VolumeTrial VolumeVariance
open VolumeSites (Valid X waveBound forceBound)
open VolumeConcentration (centered_norm restrict_residual scaled_comm)
open VolumeInfluence (comm Rate growth)
open VolumeStrong (Budget Concentrates)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1050000
set_option maxRecDepth 3300

variable {N m : ℕ} [NeZero N] [NeZero m] (δ η hbar δ' η' : ℝ) {t h : ℝ}
local notation "A₀" => lattice N m δ η hbar
local notation "v₀" => state N m δ' η' hbar
local notation "Q₀" => Q N m δ' η'
local notation "Xs" => X N m δ η hbar Q₀

theorem valid : Valid N m δ η hbar Q₀ where
  norm := Q_le δ' η'
  q _ _ hij := Q_diagonal (m := m) δ' η' hij (fun u => δ * (u.1.valMinAbs : ℝ))
  p _ _ hij := Q_momentum (m := m) δ' η' δ hbar hij (1,0)
  ψ _ _ hij := Q_diagonal (m := m) δ' η' hij (fun u => η * (u.2.valMinAbs : ℝ))
  M _ _ hij := Q_momentum (m := m) δ' η' η hbar hij (0,1)
  up _ _ hij := Q_diagonal (m := m) δ' η' hij
    (fun u => Real.exp (δ * (u.1.valMinAbs : ℝ)))
  down _ _ hij := Q_diagonal (m := m) δ' η' hij
    (fun u => Real.exp (-(δ * (u.1.valMinAbs : ℝ))))

private theorem estimate (A : Model (Space N m)) {B L : ℝ}
    (ht : |t| ≤ h) (hb : 0 ≤ B) (hl : 0 ≤ L)
    (he : ∀ r ≤ h, (∀ i, ‖comm (Xs i) ((N:ℝ)⁻¹ • A.C r)‖ ≤ B) ∧
      Rate Xs (ham A N r) L) :
    residual A (v₀).val N t ≤ Real.sqrt ((B * Real.exp (L*h))^2 / N) := by
  have ht' := (le_abs_self t).trans ht
  have hh := (abs_nonneg t).trans ht
  have hr : ∀ r ∈ uIcc 0 t, Rate Xs (ham A N r) L :=
    fun r hx => (he r (hx.2.trans (max_le hh ht'))).2
  refine (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
    (Real.sqrt_le_sqrt ?_))
  rw [← centered_norm]
  refine le_trans (b := (B * Real.exp (L*|t|))^2 / N) ?_ (by gcongr)
  refine variance_intensive δ' η' hbar _ fun i => ?_
  have hc := growth A (N:ℝ) 0 t ((N:ℝ)⁻¹ • A.C t) Xs hr (he t ht').1 (i,0)
  rw [sub_zero] at hc
  exact scaled_comm A (Nat.cast_pos.mpr (NeZero.pos N)) (Q₀ i) hc

theorem moving_residual (ht : |t| ≤ h) :
    residual (VolumeMoving.physical A₀) v₀ N t ≤
      Real.sqrt (VolumeStrong.envelope m δ η hbar h ^ 2 / N) := by
  have hv := valid (N := N) (m := m) δ η hbar δ' η'
  have hb := VolumeMoving.bound_nonneg m δ η hbar h
  refine le_trans (le_of_eq (restrict_residual (VolumeMoving.physical A₀)
    (VolumeMoving.model A₀) (fixed A₀).subtypeₗᵢ v₀ (N:ℝ) t
    (VolumeMoving.physical_U A₀ N 0 t v₀) (VolumeMoving.physical_C A₀ t))) ?_
  exact estimate δ η hbar δ' η' (VolumeMoving.model A₀) ht hb hb
    (fun _ hr => VolumeMoving.estimates hv hr)

theorem original_residual (ht : |t| ≤ h) :
    residual (regulator N m δ η hbar) v₀ N t ≤
      Real.sqrt (VolumeConcentration.envelope m δ η hbar h ^ 2 / N) := by
  have hv := valid (N := N) (m := m) δ η hbar δ' η'
  have hb := VolumeSites.bounds_nonneg m δ η hbar h
  refine le_trans (le_of_eq (restrict_residual (physical A₀)
    (model A₀) (fixed A₀).subtypeₗᵢ v₀ (N:ℝ) t
    (physical_U A₀ N 0 t v₀) (physical_C A₀ t))) ?_
  exact estimate δ η hbar δ' η' (model A₀) ht hb.1 hb.2
    (fun _ hr => hv.estimates hr)

#print axioms valid
#print axioms moving_residual
#print axioms original_residual

end ADM.Gowdy.VolumeProfile
