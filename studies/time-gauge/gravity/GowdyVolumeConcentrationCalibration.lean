import GowdyVolumeConcentrationFlight

/-! # A global inverse clock from a probability translation law -/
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

open scoped NNReal

/-- A global recalibration on log area. Differentiability is unnecessary. -/
structure Calibration (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  growth : ∀ {s t : ℝ}, s ≤ t → 3/4*(t-s) ≤ f t - f s

variable {f : ℝ → ℝ}

theorem Calibration.strict (h : Calibration f) : StrictMono f := by
  intro a b hab
  linarith [h.growth hab.le]

theorem Calibration.onto (h : Calibration f) : Function.Surjective f := by
  intro y
  let a := (4/3) * (y - f 0)
  rcases le_total 0 a with ha | ha
  · have hg := h.growth ha
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc ha h.continuous.continuousOn
      (show y ∈ Icc (f 0) (f a) from by constructor <;> dsimp [a] at * <;> linarith)
    exact ⟨x,hx⟩
  have hg := h.growth ha
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc ha h.continuous.continuousOn
    (show y ∈ Icc (f a) (f 0) from by constructor <;> dsimp [a] at * <;> linarith)
  exact ⟨x,hx⟩

theorem Calibration.stability (h : Calibration f) (s t : ℝ) : |s-t| ≤ 4/3 * |f s-f t| := by
  rcases le_total s t with he | he
  · rw [abs_of_nonpos (sub_nonpos.mpr he),abs_of_nonpos (sub_nonpos.mpr (h.strict.monotone he))]
    linarith [h.growth he]
  rw [abs_of_nonneg (sub_nonneg.mpr he),abs_of_nonneg (sub_nonneg.mpr (h.strict.monotone he))]
  linarith [h.growth he]

theorem Calibration.read (h : Calibration f) (y : ℝ) : f (Function.invFun f y) = y :=
  Function.invFun_eq (h.onto y)

theorem Calibration.recover (h : Calibration f) (t : ℝ) : Function.invFun f (f t) = t :=
  Function.leftInverse_invFun h.strict.injective t

theorem Calibration.lipschitz (h : Calibration f) : LipschitzWith (4/3) (Function.invFun f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have he := h.stability (Function.invFun f x) (Function.invFun f y)
  rw [h.read,h.read] at he
  simpa only [Real.dist_eq,NNReal.coe_div,NNReal.coe_ofNat] using he


def travel (d : ℝ → ℝ) (b : ℝ) := 3/4*b + d b

theorem calibrate {d : ℝ → ℝ} (hc : Continuous d) (hm : Monotone d) :
    Calibration (travel d) := by
  refine ⟨(continuous_const.mul continuous_id).add hc,?_⟩
  intro s t hst
  unfold travel
  linarith [hm hst]

#print axioms Calibration
#print axioms Calibration.strict
#print axioms Calibration.onto
#print axioms Calibration.stability
#print axioms Calibration.read
#print axioms Calibration.recover
#print axioms Calibration.lipschitz
#print axioms travel
#print axioms calibrate

end ADM.Gowdy.VolumeConcentration
