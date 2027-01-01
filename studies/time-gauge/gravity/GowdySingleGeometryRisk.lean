import GowdySingleGeometry

/-! # Actual spectral probability bounds for the cost of the finite launch -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Operator.Spectrum Operator.Spectrum.Occupation

/-- The hard truncation estimate requires only bounded spectral projectors. -/
theorem band_nearby (b : HilbertBasis Balanced ℂ (↥fixed))
    (U : Set Balanced) (x y : fixed) :
    ‖Coordinates.band b U x‖^2 ≤ 2*‖Coordinates.band b U y‖^2 + 2*‖x-y‖^2 := by
  let P := Coordinates.band b U
  have hc : ‖P (x-y)‖^2 ≤ ‖x-y‖^2 := by
    refine hasSum_le (fun i => ?_) (Coordinates.band_norm b U (x-y)) (Coordinates.norm_sq b (x-y))
    by_cases hi : i ∈ U
    · rw [Set.indicator_of_mem hi]
    rw [Set.indicator_of_notMem hi]
    exact sq_nonneg _
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (P x) (P y)) 2
  rw [←map_sub] at ht
  change ‖P x‖^2 ≤ 2 * ‖P y‖^2 + _
  nlinarith only [ht,hc,sq_nonneg (‖P y‖ - ‖P (x-y)‖)]

def outsideCost (m r δ : ℝ) := {z : ℝ | δ ≤ |(1/r^2)*z-m|}

theorem outside_measurable (m r δ : ℝ) : MeasurableSet (outsideCost m r δ) :=
  measurableSet_le measurable_const
    (((measurable_const.mul measurable_id).sub measurable_const).abs)

variable {s a t : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)

theorem geometric_tail (S : Finset ℕ) {r δ : ℝ} (hr : 1 ≤ r) (hd : 0 < δ) :
    let A := accumulated hs ha ht
    let D := outsideCost (geometricCost A S) r δ
    ‖projector hs ha ht D (prepared S r)‖^2 ≤ geometricError A S / r / δ^2 := by
  let A := accumulated hs ha ht
  let m := geometricCost A S
  let b := Spectrum.basis hs ha ht
  let f := Spectrum.reading hs ha ht
  let D := outsideCost m r δ
  let x := prepared S r
  have h := geometric_moment hs ha ht S hr
  have hs' := Beam.risk_series (e:=b) (f:=f) (x:=x) (h:=1/r^2) (m:=m) h.1
  change ‖Coordinates.band b (f ⁻¹' D) x‖^2 ≤ geometricError A S / r / δ^2
  rw [le_div_iff₀ (sq_pos_of_pos hd)]
  refine (hasSum_le (fun i => ?_) ((Coordinates.band_norm b (f ⁻¹' D) x).mul_right (δ^2)) hs').trans h.2
  by_cases hi : i ∈ f ⁻¹' D
  · rw [Set.indicator_of_mem hi]
    have he : δ ≤ |1/r^2 * f i - m| := hi
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hd.le he 2).trans_eq (sq_abs _)) (sq_nonneg _)
  rw [Set.indicator_of_notMem hi,zero_mul]
  exact mul_nonneg (Beam.prob_nonneg _ _ _) (sq_nonneg _)

/-- A separate spectral test on the same type of launch would observe
the classical energy integral times radius squared. This is not a
simultaneous measure of cost and the endpoint readout. -/
theorem finite_geometric_tail (S : Finset ℕ) {r δ : ℝ} (hr : 1 ≤ r) (hd : 0 < δ) :
    let A := accumulated hs ha ht
    let D := outsideCost (geometricCost A S) r δ
    (measurement hs ha ht (finiteInput S r)).real D ≤
      2 * (geometricError A S / r / δ^2) + 32*S.card/r^2 := by
  dsimp only
  rw [measureReal_def,measurement_born _ _ _ _ (outside_measurable _ _ _),
    ENNReal.toReal_ofReal (sq_nonneg _)]
  exact (band_nearby _ _ _ (prepared S r)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (geometric_tail hs ha ht S hr hd) (by norm_num))
      ((mul_le_mul_of_nonneg_left (finiteInput_error S hr) (by norm_num : (0:ℝ) ≤ 2)).trans
        (le_of_eq (by ring))))

#print axioms geometric_tail
#print axioms finite_geometric_tail

end ADM.Gowdy.Single
