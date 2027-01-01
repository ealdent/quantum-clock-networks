import GowdyVolumeConcentrationPull
import GowdyVolumeSites
import GowdyVolumeVariance

/-! # Many-body variance without a volume factor in the exponential -/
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

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem restrict_residual (A : Model E) (B : Model F) (J : E →ₗᵢ[ℂ] F)
    (v : E) (s t : ℝ) (hu : J (U A s 0 t v) = U B s 0 t (J v))
    (hc : ∀ x, J (A.C t x) = B.C t (J x)) :
    residual A v s t = residual B (J v) s t := by
  have hm : μ A v s t = μ B (J v) s t := by
    rw [μ,μ,← J.inner_map_map (U A s 0 t v),hc,hu]
  rw [VolumePhase.residual,VolumePhase.residual,hm,← J.norm_map,map_sub]
  simp only [← Complex.coe_smul,map_smul,hc,hu]

open VolumeGraph VolumeRotor VolumeTrial VolumeVariance VolumeSites
variable {N m : ℕ} [NeZero N] [NeZero m] (δ η hbar : ℝ)
local notation "Q₀" => Q N m δ η
local notation "v₀" => state N m δ η hbar
local notation "Xs" => VolumeSites.X N m δ η hbar Q₀

theorem valid : Valid N m δ η hbar Q₀ :=
  ⟨Q_le δ η,fun _ _ => Q_q δ η hbar,fun _ _ => Q_p δ η hbar,
    fun _ _ => Q_ψ δ η hbar,fun _ _ => Q_M δ η hbar,
    fun _ _ => Q_up δ η hbar,fun _ _ => Q_down δ η hbar⟩

theorem transport (A : Model (Space N m)) {B L : ℝ}
    (hl : ∀ r ∈ uIcc 0 t, VolumeInfluence.Rate Xs (ham A N r) L)
    (hb : ∀ i, ‖comm (Xs i) ((N:ℝ)⁻¹ • A.C t)‖ ≤ B) :
    residual A (v₀).val N t ^ 2 ≤ (B * Real.exp (L*|t|))^2 / N := by
  rw [← centered_norm]
  refine variance_intensive δ η hbar _ fun i => ?_
  have h := growth A (N:ℝ) 0 t ((N:ℝ)⁻¹ • A.C t) Xs hl hb (i,0)
  rw [sub_zero] at h
  exact scaled_comm A (Nat.cast_pos.mpr (NeZero.pos N)) (Q₀ i) h

#print axioms restrict_residual
#print axioms valid
#print axioms transport

end ADM.Gowdy.VolumeConcentration
