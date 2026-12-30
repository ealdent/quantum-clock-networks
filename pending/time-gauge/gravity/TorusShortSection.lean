import TorusShortCenter
import TorusPacket
import TorusHomogeneous

/-! # Choosing an arbitrary spatial section at each Planck parameter -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}
open AntiWick.Infinite.Packet.Chart (canonical canonical_eq unitFrame quantumFrame scaled_op
  scaled_symbol rawQ_scale rawP_scale)
open Homogeneous (datum datum_eq)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : Window u a)

abbrev Section := Option (Finset Site)

def retain : Section → State →L[ℝ] State
  | none => ContinuousLinearMap.id ℝ State
  | some S => cutoff S

theorem retain_mem {d : State} (hd : d ∈ domain s a) (J : Section) :
    retain J d ∈ domain s a := by
  cases J with
  | none => exact hd
  | some S => exact cutoff_mem S hd

theorem retain_weak (J : Section) (d : State) :
    weaken (retain J d) = retain J (weaken d) := by
  cases J with
  | none => rfl
  | some S => exact commute S _

theorem retain_norm (J : Section) (d : State) : ‖retain J d‖ ≤ ‖d‖ := by
  cases J with
  | none => exact le_rfl
  | some S =>
    simp only [retain,cutoff_apply,Prod.norm_def]
    exact max_le_max le_rfl (max_le_max
      (max_le_max le_rfl (LatticeAtlas.trim_norm S _))
      (max_le_max le_rfl (LatticeAtlas.trim_norm S _)))

theorem retain_distance (J : Section) (d e : State) :
    dist (retain J d) (retain J e) ≤ dist d e := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact retain_norm J _

theorem retain_datum (J : Section) (g : Fin 5) (s t : ℝ) :
    retain J (datum s g t) = datum s g t := by
  cases J with
  | none => rfl
  | some S => simp [retain,cutoff_apply,datum_eq]

def frame (h : ℝ) : ScaleTT.Frame :=
  if hh : 0 < h then quantumFrame b hh else unitFrame b

theorem frame_eq {h : ℝ} (hh : 0 < h) : frame b h = quantumFrame b hh := dif_pos hh

def choosePath (J : ℝ → Section) (h : ℝ) : Path ↥neutral :=
  match J h with
  | none => continuum (frame b h) ρ ha
  | some S => cylinder (frame b h) ρ ha S

def sample (J : Section) (z : Labels) : ℝ :=
  u.H (retain J (data b ρ ha.pos 1 s z))

theorem sample_meas (J : Section) : Measurable (sample b ρ ha J) := by
  have hs : |s-s| ≤ a := by simpa using ha.pos.le
  cases J with
  | none => exact symbol_measurable b ρ ha hs _
  | some S => exact section_measurable b ρ ha hs _ _

theorem sample_bd (J : Section) (z : Labels) : |sample b ρ ha J z| ≤ ha.major :=
  ha.estimate (retain_mem (data_mem b ρ ha.pos (by simpa using ha.pos.le) 1 z) J)

theorem sample_inv (J : Section) (j : I) :
    Invariant (AntiWick.Infinite.component j) (sample b ρ ha J) := by
  have hs : |s-s| ≤ a := by simpa using ha.pos.le
  cases J with
  | none => exact invariant (unitFrame b) ρ ha hs j
  | some S => exact section_invariant (unitFrame b) ρ ha hs S j

#print axioms retain_distance
#print axioms retain_datum
#print axioms sample_meas
#print axioms sample_bd
#print axioms sample_inv

end ADM.Quantum.TorusAtlas.Clip.Short
