import GowdyVolumeUVCalibration

/-! # Matching binary statistics identifies the area and the transported single gate -/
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

/-- Evolve the preparation and read one harmonic at the proposed log area `s`.
The Boolean selects the interference phase. This is the plus outcome. -/
def trial (U : ℝ → ℝ → Op State) (a b s : ℝ) (n : ℕ) (i : Bool) (x : State) :=
  fringe (observable s n) i (U a b x)

theorem trial_eq (hu : Composes U) (a b s : ℝ) (n : ℕ) (i : Bool) (x : State) :
    trial U a b s n i x = fringe (probe U a b n (calibration s)) i x := by
  unfold trial
  rw [fringe_eq,fringe_eq,LinearIsometryEquiv.norm_map,probe_apply,detector]
  have he (z : State) : ⟪U b a z,x⟫_ℂ = ⟪z,U a b x⟫_ℂ := by
    rw [← (U a b).inner_map_map (U b a z) x,hu _ _ _ _,hu.self]
  rw [he]

def Matches (U V : ℝ → ℝ → Op State) (a b s : ℝ) : Prop :=
  ∀ n i x, ‖x‖ = 1 → trial V a b s n i x = trial U a b b n i x

theorem Matches.area {s : ℝ} (h : Matches U V a b s) : s = b := by
  let z : State := ArealFourier.tensor Weyl.vacuum Ω
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [ArealFourier.tensor_norm,Weyl.vacuum_norm,vacuum_unit,one_mul]
  exact area_ext ((V a b).norm_map z |>.trans hz) ((U a b).norm_map z |>.trans hz)
    (fun n => h n true z hz)

theorem matches_iff (hu : Composes U) (hv : Composes V) (a b s : ℝ) :
    Matches U V a b s ↔ s = b ∧ Agrees U V calibration a b := by
  constructor
  · intro h
    have ha := h.area
    subst b
    refine ⟨rfl,fun n x => ?_⟩
    have he : probe V a s n (calibration s) = probe U a s n (calibration s) := by
      apply fringe_ext
      intro i y hy
      rw [← trial_eq hv,← trial_eq hu]
      exact h n i y hy
    rw [he]
  rintro ⟨ha,h⟩ n i x _
  subst b
  rw [trial_eq hv,trial_eq hu]
  have he : probe V a s n (calibration s) = probe U a s n (calibration s) :=
    LinearIsometryEquiv.ext (h n)
  rw [he]

#print axioms trial_eq
#print axioms Matches.area
#print axioms matches_iff

end ADM.Gowdy.VolumeUV.Rigidity
