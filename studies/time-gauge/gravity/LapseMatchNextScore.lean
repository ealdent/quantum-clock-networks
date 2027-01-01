import LapseMatchNextJets
import TorusInterpolationFlatSeries

/-! # The inverse fourth-power covariance gives an exact scalar score -/
noncomputable section
namespace ADM.LapseShell.Dual.Split
open Filter Set Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500


namespace Example
open Quantum.TorusInterpolation (lap_pair lap_read parseval)
open Quantum.TorusAtlas.Complementary (lap lap_apply lap_mean source source_read)
open Quantum.TorusAtlas.Project (readout)
open Quantum.TensorForm (K Ray)

/-- In the project's real Fourier frame the rank-two trace contributes
a factor of two, including both sine and cosine. -/
def covariance (f g : R) :=
  avg f * avg g + (1/2:ℝ) * ∑ a, ∑ b, ∑' i,
    readout (source f a b) i * readout (source g a b) i / (1 + K i ^ 2) ^ 4

theorem screen_lap (f : R) : screen f = f - lap f := by
  rw [screen,lap_apply,Fin.sum_univ_three]
  abel

theorem screen_pair (f g : R) : avg (f * screen g) = avg (screen f * g) := by
  rw [screen_lap,screen_lap,mul_sub,sub_mul,map_sub,map_sub,lap_pair]

theorem screen_avg (f : R) : avg (screen f) = avg f := by
  rw [screen_lap,map_sub,lap_mean,sub_zero]

theorem screen_read (f : R) (a b : I) (i : Quantum.TensorForm.Index) :
    readout (source (screen f) a b) i = (1 + K i ^ 2) * readout (source f a b) i := by
  have he : source (screen f) a b = source f a b - source (lap f) a b := by
    funext x y
    by_cases hx : x = a <;> by_cases hy : y = b <;> simp [source,hx,hy,screen_lap]
  rw [he,show readout (source f a b - source (lap f) a b) i =
    readout (source f a b) i - readout (source (lap f) a b) i by
      simp only [readout,pair_sub,map_sub],lap_read]
  ring

def precision (f : R) := screen (screen (screen (screen f)))

theorem inverse (f g : R) : covariance (precision f) g = avg (f*g) := by
  have he (a b : I) (i : Quantum.TensorForm.Index) :
      readout (source (precision f) a b) i * readout (source g a b) i / (1 + K i ^ 2) ^ 4 =
      readout (source f a b) i * readout (source g a b) i := by
    simp only [precision,screen_read]
    have h : 0 < 1 + K i ^ 2 := by positivity
    field_simp
  rw [covariance]
  simp only [he]
  simp only [precision,screen_avg]
  rw [← parseval,sub_mul,map_sub,smul_mul_assoc,one_mul,map_smul,smul_eq_mul]
  ring

theorem score_pair (f g : R) :
    covariance (precision f) (precision g) = avg (screen (screen f) * screen (screen g)) := by
  rw [inverse,precision,screen_pair,screen_pair]

/-- The scalar and auxiliary channels together have zero skew form,
for all four labels at once. -/
theorem scored_cancel (l m p q : R) :
    covariance (precision (l*p)) (precision (m*q)) + avg (jets.correction l m p q) =
      covariance (precision (m*p)) (precision (l*q)) + avg (jets.correction m l p q) := by
  rw [score_pair,score_pair,← map_add,← map_add,jets_cancel]

#print axioms screen_lap
#print axioms screen_pair
#print axioms screen_avg
#print axioms screen_read
#print axioms inverse
#print axioms score_pair
#print axioms scored_cancel
end Example

end ADM.LapseShell.Dual.Split
