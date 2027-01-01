import TorusShellRotation

/-! # The scaled Husimi probability measure and control of invariant events -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open TorusAtlas.Clip
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


def sample (x : ↥neutral) (h : ℝ) : Measure Labels :=
  ((law AllMode).withDensity
    (fun z => ENNReal.ofReal (‖analyze AllMode x.val z‖^2))).map
    (fun y : Labels => Real.sqrt h • y)

theorem sample_apply (x : ↥neutral) (h : ℝ) {E : Set Labels} (he : MeasurableSet E) :
    sample x h E = ENNReal.ofReal (physical x h E) := by
  have hm : Measurable (fun y : Labels => Real.sqrt h • y) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i).const_smul _
  rw [sample,Measure.map_apply hm he,withDensity_apply',physical_eq x h he,prob]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_sq x.val).integrableOn
    (ae_of_all _ fun _ => sq_nonneg _)).symm

theorem sample_real (x : ↥neutral) (h : ℝ) {E : Set Labels} (he : MeasurableSet E) :
    (sample x h).real E = physical x h E := by
  rw [measureReal_def,sample_apply x h he,ENNReal.toReal_ofReal (physical_nonneg x h he)]

theorem physical_univ (x : ↥neutral) (h : ℝ) :
    physical x h univ = ‖x‖^2 := by
  rw [physical_eq x h MeasurableSet.univ,preimage_univ,prob,setIntegral_univ,resolution_sq]
  rfl

instance sample_finite (x : ↥neutral) (h : ℝ) : IsFiniteMeasure (sample x h) := by
  rw [isFiniteMeasure_iff,sample_apply _ _ MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

theorem sample_probability {x : ↥neutral} (hx : ‖x‖ = 1) (h : ℝ) :
    IsProbabilityMeasure (sample x h) where
  measure_univ := by rw [sample_apply _ _ MeasurableSet.univ,physical_univ,hx,one_pow,ENNReal.ofReal_one]

theorem sample_compl {x : ↥neutral} (hx : ‖x‖ = 1) (h : ℝ)
    {E : Set Labels} (he : MeasurableSet E) :
    (sample x h).real Eᶜ = 1 - physical x h E := by
  rw [measureReal_compl he,sample_real _ _ MeasurableSet.univ,physical_univ,hx,one_pow,
    sample_real _ _ he]

theorem sample_control {x : ↥neutral} {U : Set Labels} {h η : ℝ} (hc : Packet.Controls U h η x)
    {T : Set Site} {R : ℝ} {q p : Slots} (hu : U ⊆ orbitTest b ρ T R q p) :
    (sample x h).real (orbitTest b ρ T R q p)ᶜ ≤ η := by
  let E := (orbitTest b ρ T R q p)ᶜ
  let f := E.indicator (fun _ => (1:ℝ))
  have hE : MeasurableSet E := (orbit_meas b ρ T R q p).compl
  have hf : Measurable f := measurable_const.indicator hE
  have hb : ∀ y, |f y| ≤ 1 := by intro y; simp [f,indicator]; split <;> norm_num
  have hi : ∀ j : I, Invariant (component j) f := by
    intro j t y
    have he : turn (component j) t y ∈ E ↔ y ∈ E :=
      not_congr (orbit_turn b ρ j t y T R q p)
    by_cases hy : y ∈ E
    · unfold f
      rw [indicator_of_mem (he.mpr hy),indicator_of_mem hy]
    unfold f
    rw [indicator_of_notMem (mt he.mp hy),indicator_of_notMem hy]
  have hn (y) : 0 ≤ Packet.scaled f h y := by
    simp only [Packet.scaled,f,indicator]
    split <;> norm_num
  have hz (y) (hy : Real.sqrt h • y ∈ U) : Packet.scaled f h y = 0 :=
    indicator_of_notMem (notMem_compl_iff.mpr (hu hy)) (fun _ => (1:ℝ))
  have hh := hc (Packet.scaled f h) (Packet.scaled_measurable hf h) (Packet.scaled_bound hb h)
    (Packet.scaled_invariant hi h) hn hz
  rw [diagonal,Complex.ofReal_re] at hh
  rw [sample_real _ _ hE]
  exact hh

#print axioms sample_probability
#print axioms sample_control

end ADM.Quantum.AntiWick.Infinite.Shell
