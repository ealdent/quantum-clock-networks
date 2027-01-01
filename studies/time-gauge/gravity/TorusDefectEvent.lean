import TorusDefectIntegral

/-! # Nonasymptotic concentration from unitary probes -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open MeasureTheory
open scoped Interval
open AntiWick.Infinite.Occupation (fock_mass)
variable {S : Finset Site} {j : I} {h r δ ε : ℝ} {x : ↥neutral}

/-- Control in probability by a compact interval of bounded probes. -/
theorem event_mass (hd : 0 < δ)
    (hp : ∀ θ ∈ Icc 0 (2/δ), ‖probe S j θ h x - exponential θ r • x‖ < ε)
    (E : Finset AllOcc) (he : ∀ μ ∈ E, δ ≤ |outside S j (h,μ) - r|) :
    ∑ μ ∈ E, ‖x.val μ‖^2 ≤ ε^2 := by
  let F (μ : AllOcc) (θ : ℝ) :=
    ‖exponential θ (outside S j (h,μ)) - exponential θ r‖^2 * ‖x.val μ‖^2
  have hf (μ : AllOcc) : Continuous (F μ) := (phase_cont _ _).mul continuous_const
  have hu (θ : ℝ) (ht : θ ∈ Icc 0 (2/δ)) : ∑ μ ∈ E, F μ θ ≤ ε^2 := by
    let y := probe S j θ h x - exponential θ r • x
    have hmass := fock_mass y.val
    have ht' := hmass.summable.sum_le_tsum E (fun _ _ => sq_nonneg _)
    rw [hmass.tsum_eq,Submodule.norm_coe] at ht'
    refine le_trans (le_of_eq ?_) (ht'.trans
      (pow_le_pow_left₀ (norm_nonneg _) (hp θ ht).le 2))
    apply Finset.sum_congr rfl
    intro μ _
    have he : y.val μ = (exponential θ (outside S j (h,μ)) - exponential θ r) * x.val μ := by
      change (probe S j θ h x).val μ - exponential θ r * x.val μ = _
      rw [probe_val,← sub_mul]
    rw [he,norm_mul,mul_pow]
  have hc : Continuous (fun θ => ∑ μ ∈ E, F μ θ) := continuous_finset_sum _ fun μ _ => hf μ
  have hm : 0 < 2/δ := by positivity
  have hv := intervalIntegral.integral_mono_on (μ:=volume) hm.le
    (hc.intervalIntegrable _ _) intervalIntegrable_const hu
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_finset_sum (fun μ _ => (hf μ).intervalIntegrable _ _)] at hv
  apply le_of_mul_le_mul_left _ hm
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) hv
  intro μ hμ
  unfold F
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right (integrated hd (he μ hμ)) (sq_nonneg _)

#print axioms event_mass

end ADM.Quantum.TorusAtlas.Clip.Defect
