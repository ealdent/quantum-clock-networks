import TorusRayPackets

/-! # The invariant miss event has asymptotically zero probability -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Ray
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
variable {S : Finset Site}
variable (z : Mode S → ℂ) (hz : ∀ i, ‖z i‖ = 1)
variable (f : (Mode S → ℂ) → ℝ) (hf : Measurable f)
    (hi : ∀ j : I, Invariant (component j) (cylinder f))

def missProb (L ε : ℝ) (x : ↥neutral) :=
  (⟪x.val,operator (miss ε L (cylinder f)) (miss_measurable _ _ (cylinder_measurable hf))
    (miss_bound _ _ _) x.val⟫_ℂ).re

theorem missProb_nonneg (L ε : ℝ) (x : ↥neutral) : 0 ≤ missProb f hf L ε x :=
  operator_positive _ _ _ (miss_nonneg _ _ _) x.val

include hz hi

theorem missProb_bound (L ε δ : ℝ) (n : ℕ)
    (h : ∀ y, miss ε L f y ≤ tailSymbol z δ n y) :
    missProb f hf L ε (packet z n) ≤ penalty S n *
      (∫ y, tailSymbol z δ n y * Real.exp (-(∑ i, ‖center z n i - y i‖^2)) ∂area (Mode S)) := by
  refine le_trans (prepared_le _ (miss_measurable ε L (cylinder_measurable hf))
    (miss_bound _ _ _) (invariant_miss ε L (cylinder f) hi) (miss_nonneg _ _ _)
    (source z n) (penalty_nonneg S n) (mass z hz n)) ?_
  apply mul_le_mul_of_nonneg_left _ (penalty_nonneg S n)
  rw [← insert_diagonal (tailSymbol z δ n) (tail_meas _ _ _) (tail_bound _ _ _)]
  exact operator_mono _ _ _ _ _ (fun w => h (w ∘ embed S)) (source z n)

theorem missProb_limit (L : ℝ)
    (hl : Tendsto (fun w : ℝ × (Mode S → ℂ) => f (w.1 • w.2)) (atTop ×ˢ 𝓝 z) (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => missProb f hf L ε (packet z n)) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,he⟩ := tail_dominates z f L hl hε
  refine squeeze_zero' (Eventually.of_forall (fun n => missProb_nonneg f hf L ε _)) ?_
    (tail_limit z hδ)
  filter_upwards [he] with n hn
  exact missProb_bound z hz f hf hi L ε δ n hn

#print axioms missProb_bound
#print axioms missProb_limit
end ADM.Quantum.AntiWick.Infinite.Ray
