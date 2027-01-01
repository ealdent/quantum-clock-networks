import TorusSectorError

/-! # Occupation averages as bounded tests on the neutral subspace -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open MeasureTheory Charge
open TorusAtlas.Clip.Defect (Escaped limitFilter Concentrated large_sections small_h)
open TorusQuantum (Mode)
variable {K : Set Labels} {ψ : ℝ → ↥neutral} {x : ↥neutral} {h C B : ℝ}

open Occupation (fock_mass)

def mean (x : ↥neutral) (f : AllOcc → ℝ) := ∑' μ, ‖x.val μ‖^2 * f μ

theorem total (hx : ‖x‖ = 1) :
    HasSum (fun μ => ‖x.val μ‖^2) 1 := by
  simpa only [Submodule.norm_coe,hx,one_pow] using fock_mass x.val

theorem mean_hasSum (x : ↥neutral) {f : AllOcc → ℝ} (hf : ∀ μ, f μ ∈ Icc (0:ℝ) 1) :
    HasSum (fun μ => ‖x.val μ‖^2 * f μ) (mean x f) := by
  refine Summable.hasSum (Summable.of_nonneg_of_le
    (fun μ => mul_nonneg (sq_nonneg _) (hf μ).1) ?_ (fock_mass x.val).summable)
  exact fun μ => mul_le_of_le_one_right (sq_nonneg _) (hf μ).2

theorem mean_nonneg (x : ↥neutral) {f : AllOcc → ℝ} (hf : ∀ μ, 0 ≤ f μ) :
    0 ≤ mean x f := tsum_nonneg fun μ => mul_nonneg (sq_nonneg _) (hf μ)

theorem mean_congr (x : ↥neutral) {f g : AllOcc → ℝ}
    (he : ∀ μ, momentum μ = 0 → f μ = g μ) :
    mean x f = mean x g := by
  apply tsum_congr
  intro μ
  by_cases h0 : momentum μ = 0
  · rw [he μ h0]
  simp [x.property μ h0]

#print axioms total
#print axioms mean_hasSum
#print axioms mean_nonneg
#print axioms mean_congr

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
