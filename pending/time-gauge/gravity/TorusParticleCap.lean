import TorusChargeCost

/-! # Particle caps do not enforce the classical momentum constraint -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Cost
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Charge
variable {α : Labels} {ψ : ℝ → ↥neutral} {C : ℝ}

theorem count_budget (p : ℝ × AllOcc) : budget (fun _ => 1) p = (p.2.card : ℝ) * p.1 := by
  have h : ∀ μ : AllOcc, (μ.map (fun _ => (1:ℝ))).sum = (μ.card : ℝ) := by
    intro μ
    simp
  rw [budget,h,mul_comm]

theorem count_necessary (hp : Localized α ψ)
    (h : ∃ᶠ p in occupationLaw ψ, (p.2.card:ℝ)*p.1 ≤ C) :
    SquareSummable α ∧ power α ≤ C := by
  have hf (F : Finset AllMode) : ∑ i ∈ F, ‖α i‖^2 ≤ C := by
    have hi := slice_limit hp F (fun _ => 1)
    simp only [mul_one] at hi
    apply le_of_tendsto_of_frequently hi
    refine (h.and_eventually (positive ψ)).mono fun p h' => ?_
    exact (slice_le F (w:=fun _ => 1) (fun _ => zero_le_one) p h'.2.le).trans
      ((count_budget p).le.trans h'.1)
  have ha := summable_of_sum_le (fun i => sq_nonneg _) hf
  exact ⟨ha,le_of_tendsto' ha.hasSum hf⟩

def HardCount (α : Labels) (C : ℝ) : Prop :=
  ∃ ψ : ℝ → ↥neutral, Localized α ψ ∧
    (∀ h, ψ h ∈ TorusAtlas.Clip.Boundary.particles) ∧
    (α ≠ 0 → ∀ h, ⟪vacuum,ψ h⟫_ℂ = 0) ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ μ, (ψ h).val μ ≠ 0 → (μ.card:ℝ)*h ≤ C

theorem count_iff : HardCount α C ↔ SquareSummable α ∧ power α ≤ C := by
  constructor
  · rintro ⟨ψ,hp,_,_,hc⟩
    haveI := probability_neBot hp.unit
    apply count_necessary hp
    exact ((nonzero_ae ψ).and ((parameter ψ).eventually hc) |>.mono fun p h =>
      h.2 _ h.1).frequently
  rintro ⟨ha,hc⟩
  obtain ⟨ψ,hp,hf,hv,hh⟩ := exists_endpoint_packet α ha
  exact ⟨ψ,hp,hf,hv,hh.mono fun _ h μ hμ => (h μ hμ).trans hc⟩

#print axioms count_necessary
#print axioms count_iff

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
