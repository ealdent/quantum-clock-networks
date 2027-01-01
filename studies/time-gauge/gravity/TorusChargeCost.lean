import TorusChargeCostMatched
import TorusChargeCostSharp

/-! # Exact preparation cost and the residual Einstein constraint

The minimum linear frequency budget is the classical first moment plus
the Euclidean norm of the translation defect. At matched oscillator widths
absence of any surcharge is precisely the full chart vacuum condition.
-/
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
variable {s c : ℝ} {d : TorusAtlas.State} (u : Atlas s c)
variable (ρ : TorusQuantum.Width) (unit : ℝ) (hu : 0 < unit)

/-- The chart scale is the first coordinate of the classical data. -/
def freeAt (d : TorusAtlas.State) :=
  Real.exp d.1 * ∑' i, free d.1 d.2.1 d.2.2 i

def labelAt (d : TorusAtlas.State) :=
  canonical (ScaleTT.Frame.instant d.1 unit hu) ρ d.2.1 d.2.2

/-- No summability premise is needed at the instantaneous oscillator widths. -/
theorem instant_threshold (hd : Ball s u.t d) (B : ℝ) :
    (∃ ψ : ℝ → ↥neutral, Localized (labelAt ρ unit hu d) ψ ∧ Within ψ B) ↔
      freeAt d + size (u.charge d) ≤ B := by
  rw [mean_iff,← hard_iff]
  exact matched_threshold _ ρ u hd (instant_matched d.1 unit hu)

/-- A test using the massless frequency budget of the free quadratic tensor
sector, with no allowed excess. The chart supplies the exact constraints. -/
theorem instant_vacuum_iff (hd : Ball s u.t d) :
    LatticeExact.Vacuum c (u.z d) (u.W d) ↔
      ∃ ψ : ℝ → ↥neutral, Localized (labelAt ρ unit hu d) ψ ∧ Within ψ (freeAt d) := by
  rw [mean_iff,← hard_iff]
  exact (matched_vacuum _ ρ u hd (instant_matched d.1 unit hu)).symm

theorem instant_stress (hd : Ball s u.t d)
    (hp : Localized (labelAt ρ unit hu d) ψ)
    (hw : Within ψ (freeAt d + size (u.charge d))) :
    ∀ a b : Option I, Converges ψ (fun x => stress4 x a b) (block (u.charge d) a b) := by
  apply chart_stress (ScaleTT.Frame.instant d.1 unit hu) ρ u hd hp
  rw [(matched_first _ ρ (instant_matched d.1 unit hu) d.2.1 d.2.2).2.2]
  exact hw

#print axioms instant_threshold
#print axioms instant_vacuum_iff
#print axioms instant_stress

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
