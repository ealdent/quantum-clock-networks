import TorusDefectExponential

/-! # From occupation probability to Hilbert norm for a phase probe -/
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

open AntiWick.Infinite.Occupation (fock_mass)
open AntiWick.Infinite.Packet.Charge (eventually_probability)
variable {j : I} {S : Finset Site} {θ h r ε : ℝ} {x : ↥neutral}

theorem phase_error (hx : ‖x‖ = 1) (he : 0 < ε)
    (hbad : ∀ E : Finset AllOcc, (∀ μ ∈ E,
      ¬ ‖exponential θ (outside S j (h,μ)) - exponential θ r‖ < ε/2) →
      ∑ μ ∈ E, ‖x.val μ‖^2 ≤ ε^2/16) :
    ‖probe S j θ h x - exponential θ r • x‖ < ε := by
  let f (μ : AllOcc) := exponential θ (outside S j (h,μ)) - exponential θ r
  let y := probe S j θ h x - exponential θ r • x
  have h1 : ∀ μ, y.val μ = f μ * x.val μ := by
    intro μ
    change (probe S j θ h x).val μ - exponential θ r * x.val μ = _
    rw [probe_val,← sub_mul]
  have hh (F : Finset AllOcc) : ∑ μ ∈ F, ‖y.val μ‖^2 ≤ ε^2/2 := by
    have hmass := fock_mass x.val
    have ht := hmass.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)
    rw [hmass.tsum_eq,Submodule.norm_coe,hx,one_pow] at ht
    let E := F.filter fun μ => ¬ ‖f μ‖ < ε/2
    have hl := hbad E (fun _ hμ => (Finset.mem_filter.mp hμ).2)
    calc
      _ ≤ (ε/2)^2 * ∑ μ ∈ F, ‖x.val μ‖^2 + 4 * ∑ μ ∈ E, ‖x.val μ‖^2 := by
        dsimp only [E]
        rw [Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro μ _
        rw [h1,norm_mul,mul_pow]
        split
        · have hm : ‖f μ‖ ≤ 2 := by
            refine (norm_sub_le _ _).trans ?_
            rw [exponential_norm,exponential_norm]
            norm_num
          nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hm 2)
            (sq_nonneg ‖x.val μ‖),mul_nonneg (sq_nonneg (ε/2)) (sq_nonneg ‖x.val μ‖)]
        · rename_i ha
          rw [mul_zero,add_zero]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (not_not.mp ha).le 2) (sq_nonneg _)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (ε/2)),hl]
  have hh' := le_of_tendsto' (fock_mass y.val) hh
  rw [Submodule.norm_coe] at hh'
  exact lt_of_pow_lt_pow_left₀ 2 he.le (hh'.trans_lt (half_lt_self (sq_pos_of_pos he)))

#print axioms phase_error

end ADM.Quantum.TorusAtlas.Clip.Defect
