import TorusOrbitBoundAngles

/-! # A continuous orbit value without differentiating a minimum -/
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

def orbitFloor (e : Labels → ℝ) (z : Labels) :=
  sInf ((fun θ => e (shiftLabel θ z)) '' angleBox)

variable {e : Labels → ℝ}

theorem orbitFloor_continuous (he : Continuous e) :
    Continuous (orbitFloor e) :=
  angleBox_compact.continuous_sInf (f := fun z θ => e (shiftLabel θ z))
    (he.comp continuous_shiftLabel)

theorem orbitFloor_least (he : Continuous e) (z : Labels) :
    IsLeast ((fun θ => e (shiftLabel θ z)) '' angleBox) (orbitFloor e z) := by
  have hθ : Continuous (fun θ => e (shiftLabel θ z)) := by
    have h : Continuous (fun θ : I → ℝ => (z,θ)) := continuous_const.prodMk continuous_id
    have h' := (he.comp continuous_shiftLabel).comp h
    simpa only [Function.comp_def] using h'
  obtain ⟨θ,hθ₀,hθ'⟩ := angleBox_compact.exists_isMinOn angleBox_nonempty hθ.continuousOn
  have h : IsLeast ((fun θ => e (shiftLabel θ z)) '' angleBox) (e (shiftLabel θ z)) :=
    ⟨mem_image_of_mem _ hθ₀,by rintro _ ⟨u,hu,rfl⟩; exact hθ' hu⟩
  rw [orbitFloor,h.csInf_eq]
  exact h

theorem orbitFloor_le (he : Continuous e) (z : Labels) (θ : I → ℝ) :
    orbitFloor e z ≤ e (shiftLabel θ z) := by
  obtain ⟨θ',hθ',h⟩ := shiftLabel_reduce θ
  rw [← h]
  exact (orbitFloor_least he z).2 (mem_image_of_mem _ hθ')

theorem orbitFloor_invariant (he : Continuous e) (j : I) :
    Invariant (direction j) (orbitFloor e) := by
  intro l z
  rw [← shiftLabel_one]
  apply le_antisymm
  · obtain ⟨θ,_,h⟩ := (orbitFloor_least he z).1
    have h' := orbitFloor_le he (shiftLabel (Pi.single j l) z) (θ - Pi.single j l)
    rw [shiftLabel_plus,sub_add_cancel] at h'
    exact h'.trans_eq h
  · obtain ⟨θ,_,h⟩ := (orbitFloor_least he (shiftLabel (Pi.single j l) z)).1
    dsimp only at h
    rw [← h,shiftLabel_plus]
    exact orbitFloor_le he z _

structure OrbitMinimum (T : ℝ) (E : ℝ → Labels → ℝ) (F : ℝ → Detector) : Prop where
  lower : ∀ t, |t| ≤ T → ∀ z θ, (F t).value z ≤ E t (shiftLabel θ z)
  attains : ∀ t, |t| ≤ T → ∀ z, ∃ θ ∈ angleBox, E t (shiftLabel θ z) = (F t).value z

#print axioms orbitFloor_continuous
#print axioms orbitFloor_invariant
end ADM.Quantum.Osgood
