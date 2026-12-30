import TorusChargeCostThreshold

/-! # Exact link to the residual Einstein translation constraint -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Cost
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

open Charge
variable {α β : Labels} {ψ : ℝ → ↥neutral}


open TorusAtlas (Atlas Ball)
open Chart (canonical)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
variable {s c : ℝ} {d : TorusAtlas.State} (u : Atlas s c)

/-- Absolute first summability identifies the vector in the endpoint cost
with the negative residual chart charge. The signs are fixed by encode. -/
theorem chart_charge (hd : Ball s u.t d)
    (ha : HasFirst (canonical b ρ d.2.1 d.2.2)) :
    flow (canonical b ρ d.2.1 d.2.2) = -u.charge d :=
  funext fun j => (ha.paired_sum j).unique (Chart.sum b ρ u hd j)

theorem chart_iff (hd : Ball s u.t d) {B : ℝ} :
    Hard (canonical b ρ d.2.1 d.2.2) B ↔
      HasFirst (canonical b ρ d.2.1 d.2.2) ∧
      first (canonical b ρ d.2.1 d.2.2) + size (u.charge d) ≤ B := by
  rw [hard_iff]
  exact and_congr_right fun ha => by rw [minimum,chart_charge b ρ u hd ha,size_neg]

theorem chart_exact (hd : Ball s u.t d)
    (ha : HasFirst (canonical b ρ d.2.1 d.2.2)) :
    Hard (canonical b ρ d.2.1 d.2.2) (first (canonical b ρ d.2.1 d.2.2)) ↔
      LatticeExact.Vacuum c (u.z d) (u.W d) := by
  rw [chart_iff b ρ u hd,u.vacuum_iff hd]
  simp only [ha,true_and,add_le_iff_nonpos_right,← size_eq_zero]
  exact ⟨fun h => le_antisymm h (size_nonneg _),fun h => h.le⟩

theorem chart_stress (hd : Ball s u.t d)
    (hp : Localized (canonical b ρ d.2.1 d.2.2) ψ)
    (hc : Within ψ (first (canonical b ρ d.2.1 d.2.2) + size (u.charge d))) :
    ∀ a e : Option I, Converges ψ (fun x => stress4 x a e) (block (u.charge d) a e) := by
  have he := chart_charge b ρ u hd (within_necessary hp hc).1
  have ht := (rigidity hp (by rw [minimum,he,size_neg]; exact hc)).1
  rwa [he,neg_neg] at ht

#print axioms chart_iff
#print axioms chart_exact
#print axioms chart_stress

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
