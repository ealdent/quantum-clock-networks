import GowdyVolumeConcentrationReadout

/-! # Pure translations survive a simultaneous two-field refinement -/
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

open VolumeKernel VolumeSharp

instance sites_ne (B : ℕ → ℝ) (n : ℕ) : NeZero (sites B n) :=
  ⟨by unfold sites; omega⟩

def fieldBudget (hbar : ℝ) : ℕ → ℝ :=
  budget (fun n => (n+2)^2) (fun n => ((n:ℝ)+2)⁻¹) (fun n => ((n:ℝ)+2)⁻¹) hbar

theorem wide_grid {hbar : ℝ} (hp : hbar ≠ 0)
    {B : ℕ → ℝ} (hB : ∀ n, |fieldBudget hbar n| ≤ |B n|) :
    ∃ (φ : ℕ → ℕ) (F : Plane → ℝ) (K : Kernel) (f g d : ℝ → ℝ),
      StrictMono φ ∧ Coherent (sites B) (fun n => (n+2)^2)
        (fun n => ((n:ℝ)+2)⁻¹) (fun n => ((n:ℝ)+2)⁻¹) hbar φ F K f g d :=
  extract_rotor (standard B hp) (separated _ _ _ hbar hB)
    (fun n => by positivity) (fun n => by positivity)

/-- The field ranges diverge for both polarizations. The number of spatial
sites is chosen to dominate the local interaction bound on expanding intervals. -/
theorem coherent_limit {hbar : ℝ} (hp : hbar ≠ 0) :
    ∃ (φ : ℕ → ℕ) (F : Plane → ℝ) (K : Kernel) (f g d : ℝ → ℝ),
      StrictMono φ ∧ Coherent (sites (fieldBudget hbar)) (fun n => (n+2)^2)
        (fun n => ((n:ℝ)+2)⁻¹) (fun n => ((n:ℝ)+2)⁻¹) hbar φ F K f g d :=
  wide_grid hp (fun _ => le_rfl)

#print axioms sites_ne
#print axioms fieldBudget
#print axioms wide_grid
#print axioms coherent_limit

end ADM.Gowdy.VolumeConcentration
