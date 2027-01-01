import GowdyVolumeUVTrial

/-! # Signed dynamics and clock calibration from future binary probabilities -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
variable {w a b t k : ℝ} {n : ℕ}


open VolumeUVDirect (constLift constLift_ae)
open History (Kin)
open MeasureTheory Set
open Product (site)
variable {U : ℝ → ℝ → Op State} {S : Set ℝ} {T : State →L[ℂ] State}

variable {G : ℝ → ℝ}

variable {V : ℝ → ℝ → Op State} {c : ℝ}

open History (Dynamics)
variable {D E : Dynamics State}

open Binary (fringe fringe_ext fringe_eq)
open Field (observable point)

/-- Only the second slice of each trial is measured, with the candidate's own calibration. -/
def Forecast (U V : ℝ → ℝ → Op State) (τ : ℝ → ℝ) : Prop :=
  ∀ a, ∀ᶠ b in 𝓝[>] a, Matches U V a b (τ b)

theorem Forecast.area {τ : ℝ → ℝ} (h : Forecast U V τ) (ht : Continuous τ) : τ = id := by
  funext a
  have he : τ =ᶠ[𝓝[>] a] id := (h a).mono fun _ h' => h'.area
  exact tendsto_nhds_unique (ht.continuousWithinAt (x := a) (s := Ioi a))
    ((continuous_id.continuousWithinAt (x := a) (s := Ioi a)).congr' he.symm)

theorem forecast_iff (hu : Propagates D.U) {τ : ℝ → ℝ} (ht : Continuous τ) :
    Forecast D.U E.U τ ↔ τ = id ∧ ∃ L, Realizes E.U L := by
  rw [← future_iff hu calibration_cont calibration_ne]
  constructor
  · intro h
    exact ⟨h.area ht, fun a => (h a).mono fun b hb =>
      ((matches_iff D.comp E.comp a b (τ b)).mp hb).2⟩
  rintro ⟨rfl,h⟩ a
  exact (h a).mono fun b hb => (matches_iff D.comp E.comp a b b).mpr ⟨rfl,hb⟩

/-- No prior pair or momentum law on the competing dynamics. -/
theorem prediction_iff (E : Dynamics State) {τ : ℝ → ℝ} (ht : Continuous τ) :
    Forecast (flow (fun _ => 0)) E.U τ ↔ τ = id ∧ ∃ L, Realizes E.U L :=
  forecast_iff (D := history (continuous_const (y := (0:ℝ)))) (E := E)
    (implements_flow (fun _ => 0)).propagates ht

#print axioms Forecast.area
#print axioms forecast_iff
#print axioms prediction_iff

end ADM.Gowdy.VolumeUV.Rigidity
