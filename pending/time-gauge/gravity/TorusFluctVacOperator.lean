import TorusFluctVac

/-! # The physical vacuum and the initial orbit detector -/
noncomputable section
namespace ADM.Quantum.Osgood.Noise
open MeasureTheory
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (coefficient envelope envelope_pos site)
open TorusAtlas (Atlas weaken weakCoord)
open TorusAtlas.Clip (Window Slots rawQ rawP data)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

variable {s c a T h : ℝ} {u : Atlas s c}

/-- The neutral vacuum is the empty occupation ket. Its exact matrix
element is the unweighted product integral. -/
theorem detector_vacuum (D : Detector) :
    expect D.act vacuum = ∫ z, D.value z ∂law AllMode := by
  rw [expect,Detector.act,vacuum,physical_matrix,matrix]
  simp [coeff,factorials,Bargmann.mono_zero,integral_complex_ofReal]

/-- Express the label scale as the square root of Planck's parameter. -/
theorem vacuum_planck (w : Window u a) (frame : ScaleTT.Frame)
    (hw : ∀ i, frame.width i = 1) (ρ : TorusQuantum.Width)
    (hh : 0 < h) (hh' : h ≤ 1) :
    Integrable (fun z : Labels =>
      vacuumEnergy (weaken (data frame ρ w.pos (Real.sqrt h) s z))) (law AllMode) ∧
    (∫ z : Labels, vacuumEnergy (weaken (data frame ρ w.pos (Real.sqrt h) s z)) ∂law AllMode) ≤
      vacuumConstant s a ρ * h ^ (9/10:ℝ) := by
  have hv := vacuum_rate s w.pos frame hw ρ (Real.sqrt_pos.mpr hh) (Real.sqrt_le_one.mpr hh')
  rwa [show (Real.sqrt h) ^ ((9:ℝ)/5) = h ^ ((9:ℝ)/10) by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hh.le]
    norm_num] at hv

/-- A physical orbit minimum lies below the unshifted cost. The same
constant therefore bounds its actual vacuum expectation at time zero. -/
theorem vacuum_orbit_initial (w : Window u a) (frame : ScaleTT.Frame)
    (hw : ∀ i, frame.width i = 1) (ρ : TorusQuantum.Width) (ht : 0 ≤ T)
    {F : ℝ → Detector} (hF : OrbitMinimum T (costAt frame ρ w vacuumEnergy) F)
    (hh : 0 < h) (hh' : h ≤ 1) :
    0 ≤ expect ((F 0).dilate (atPlanck frame h).unit).act vacuum ∧
    expect ((F 0).dilate (atPlanck frame h).unit).act vacuum ≤
      vacuumConstant s a ρ * h ^ (9/10:ℝ) := by
  have ht0 : |(0:ℝ)| ≤ T := by rwa [abs_zero]
  rw [atPlanck_pos frame hh,detector_vacuum]
  let D := (F 0).dilate (Real.sqrt h)
  change 0 ≤ (∫ z, D.value z ∂law AllMode) ∧ (∫ z, D.value z ∂law AllMode) ≤ _
  constructor
  · refine integral_nonneg fun z => ?_
    obtain ⟨θ,_,he⟩ := hF.attains 0 ht0 (Real.sqrt h • z)
    exact (vacuumEnergy_pos _).trans_eq he
  have hD : Integrable D.value (law AllMode) :=
    (integrable_const D.cap).mono' D.measurable.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact D.bounded z)
  obtain ⟨hi,hb⟩ := vacuum_planck w frame hw ρ hh hh'
  refine (integral_mono hD hi fun z => ?_).trans hb
  have hz := hF.lower 0 ht0 (Real.sqrt h • z) 0
  rw [shiftLabel_zero,costAt,rawState,add_zero,data,Packet.Chart.rawQ_scale,
    Packet.Chart.rawP_scale] at hz
  exact hz

#print axioms detector_vacuum
#print axioms vacuum_planck
#print axioms vacuum_orbit_initial
end ADM.Quantum.Osgood.Noise
