import TorusOrbitBoundTranslate

/-! # Compact angular parameter on the full lattice -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

open TorusAtlas (cutoff weaken)
open TorusAtlas.Clip (data time time_mem)
open TorusQuantum (modeIn)
open AntiWick.Infinite (law operator operator_strong operator_distance)
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)} {M : ℝ}

open Bargmann (phase phase_norm)
open AntiWick.Infinite.Packet (turn_continuous turn_compose turn_commute turn_period)


variable {E : ℝ → Labels → ℝ}
open scoped Real

theorem continuous_shiftLabel :
    Continuous (fun p : Labels × (I → ℝ) => shiftLabel p.2 p.1) := by
  apply continuous_pi
  intro i
  simp only [shiftLabel,turn,phase]
  fun_prop

@[simp] theorem shiftLabel_zero (z : Labels) : shiftLabel 0 z = z := by
  ext1 i
  simp [shiftLabel,turn,phase]

theorem shiftLabel_plus (θ θ' : I → ℝ) (z : Labels) :
    shiftLabel θ (shiftLabel θ' z) = shiftLabel (θ + θ') z := by
  unfold shiftLabel
  rw [turn_commute 2 0,turn_commute 1 0,turn_compose 0,turn_commute 2 1,
    turn_compose 1,turn_compose 2]
  rfl

theorem shiftLabel_one (j : I) (l : ℝ) (z : Labels) :
    shiftLabel (Pi.single j l) z = turn (direction j) l z := by
  ext1 i
  fin_cases j <;> simp [shiftLabel,turn,phase,direction]

def angleBox : Set (I → ℝ) := Icc 0 (fun _ => 2*π)

theorem angleBox_nonempty : angleBox.Nonempty :=
  ⟨0,le_rfl,fun _ => show (0:ℝ) ≤ 2*π by positivity⟩

theorem angleBox_compact : IsCompact angleBox := isCompact_Icc

theorem shiftLabel_reduce (θ : I → ℝ) :
    ∃ θ' ∈ angleBox, ∀ z, shiftLabel θ' z = shiftLabel θ z := by
  have hp : 0 < 2*π := by positivity
  let θ' := fun j => toIcoMod hp 0 (θ j)
  refine ⟨θ',⟨fun j => (toIcoMod_mem_Ico' hp (θ j)).1,
    fun j => (toIcoMod_mem_Ico' hp (θ j)).2.le⟩,fun z => ?_⟩
  have h (j : I) (y : Labels) :
      turn (AntiWick.Infinite.component j) (θ' j) y = turn (AntiWick.Infinite.component j) (θ j) y :=
    (turn_period j y).sub_zsmul_eq (toIcoDiv hp 0 (θ j))
  rw [shiftLabel,shiftLabel,h 0,h 1,h 2]

#print axioms shiftLabel_reduce
end ADM.Quantum.Osgood
