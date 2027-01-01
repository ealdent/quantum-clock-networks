import GowdyBeamRatio

/-! # A physical joint PVM with endpoint-independent charge marginal -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Operator.Spectrum Operator.Spectrum.Occupation
open scoped Classical
variable {B C : Prescription} (H : Strict B) (G : Strict C)
  (S : Set ℕ) (x : fixed)

def result (B : Prescription) (S : Set ℕ) (z : Balanced) :=
  (value B S z,signed 0 z)

def jointBand (H : Strict B) (S : Set ℕ) (D : Set (ℝ × ℝ)) :=
  Coordinates.band H.eigenbasis (result B S ⁻¹' D)

def jointLaw (H : Strict B) (S : Set ℕ) (x : fixed) : Measure (ℝ × ℝ) :=
  Measure.sum fun z => (ENNReal.ofReal (prob H.eigenbasis x z)) • Measure.dirac (result B S z)

theorem rectangles (U V : Set ℝ) :
    jointBand H S (U ×ˢ V) x = resolved H S U (fluxProject G 0 V x) := by
  rw [flux_independent G H]
  unfold jointBand resolved fluxProject Coordinates.spectral
  rw [Coordinates.band_inter]
  rfl

theorem joint_born {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) :
    jointLaw H S x D = ENNReal.ofReal (‖jointBand H S D x‖^2) := by
  have he := Coordinates.band_norm H.eigenbasis (result B S ⁻¹' D) x
  rw [jointLaw,Measure.sum_apply _ hD,jointBand,←he.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg _ he.summable]
  · refine tsum_congr fun z => ?_
    rw [Measure.smul_apply,Measure.dirac_apply' _ hD]
    by_cases hz : result B S z ∈ D <;> simp [hz,prob]
  · intro z
    by_cases hz : result B S z ∈ D <;> simp [hz]

theorem joint_probability (hx : ‖x‖ = 1) : IsProbabilityMeasure (jointLaw H S x) := by
  constructor
  rw [joint_born H S x MeasurableSet.univ,jointBand,Set.preimage_univ,Coordinates.band_univ,hx]
  simp

theorem joint_energy (A h : ℝ) :
    Measure.map Prod.fst (jointLaw H S (initial A h)) = bandLaw H S A h := by
  apply Measure.ext
  intro D hD
  rw [Measure.map_apply measurable_fst hD,joint_born H S _ (measurable_fst hD),
    resolved_born H S A h hD]
  rfl

theorem joint_charge :
    Measure.map Prod.snd (jointLaw H S x) = chargeLaw G 0 x := by
  apply Measure.ext
  intro D hD
  rw [Measure.map_apply measurable_snd hD,joint_born H S _ (measurable_snd hD),
    chargeLaw,Coordinates.born _ _ _ hD]
  change ENNReal.ofReal (‖fluxProject H 0 D x‖^2) = ENNReal.ofReal (‖fluxProject G 0 D x‖^2)
  rw [flux_independent H G]

#print axioms rectangles
#print axioms joint_born
#print axioms joint_probability
#print axioms joint_energy
#print axioms joint_charge

end ADM.Gowdy.Beam
