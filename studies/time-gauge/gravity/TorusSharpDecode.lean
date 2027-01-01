import TorusSharpDecodeMeter

/-! # Bounded continuous inverse readings for a saturated shear -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 740000

variable {a k L t : ℝ}

/-- Invert only after clamping the readout to the image of the physical
interval [-L,L]. For positive a and k and nonnegative L the inverse is
always evaluated inside the open range of the measured response. -/
def decode (a k L y : ℝ) : ℝ :=
  let f := smear (meter a k)
  Function.invFun f (max (f (-L)) (min (f L) y))

theorem meter_decode (ha : 0 < a) (hk : 0 < k) (hL : 0 ≤ L) (y : ℝ) :
    smear (meter a k) (decode a k L y) =
      max (smear (meter a k) (-L)) (min (smear (meter a k) L) y) := by
  apply Function.invFun_eq
  let f := smear (meter a k)
  change max (f (-L)) (min (f L) y) ∈ range f
  have hl : f (-L) ∈ Ioo (-(a/2)) (a/2) := (meter_range ha hk) ▸ mem_range_self _
  have hr : f L ∈ Ioo (-(a/2)) (a/2) := (meter_range ha hk) ▸ mem_range_self _
  have he := (meter_strict ha hk).monotone (neg_le_self hL)
  rw [show range f = _ from meter_range ha hk]
  exact ⟨hl.1.trans_le (le_max_left _ _),
    lt_of_le_of_lt (max_le he (min_le_left _ _)) hr.2⟩

theorem decode_continuous (ha : 0 < a) (hk : 0 < k) (hL : 0 ≤ L) :
    Continuous (decode a k L) := by
  have he := (meter_strict ha hk).isEmbedding_of_ordConnected
    (by rw [meter_range ha hk]; exact ordConnected_Ioo)
  rw [he.continuous_iff]
  simp only [Function.comp_def,meter_decode ha hk hL]
  exact continuous_const.max (continuous_const.min continuous_id)

theorem decode_bound (ha : 0 < a) (hk : 0 < k) (hL : 0 ≤ L) (y : ℝ) :
    |decode a k L y| ≤ L := by
  have h := meter_strict ha hk
  rw [abs_le,← h.le_iff_le,← h.le_iff_le (a:=decode a k L y) (b:=L),
    meter_decode ha hk hL]
  exact ⟨le_max_left _ _,max_le (h.monotone (neg_le_self hL)) (min_le_left _ _)⟩

theorem decode_exact (ha : 0 < a) (hk : 0 < k) (hL : 0 ≤ L) (t : ℝ) :
    decode a k L (smear (meter a k) t) = max (-L) (min L t) := by
  have h := meter_strict ha hk
  apply h.injective
  rw [meter_decode ha hk hL,h.monotone.map_max,h.monotone.map_min]

theorem decode_recover (ha : 0 < a) (hk : 0 < k) (ht : |t| ≤ L) :
    decode a k L (smear (meter a k) t) = t := by
  rw [decode_exact ha hk ((abs_nonneg t).trans ht),min_eq_right (abs_le.mp ht).2,
    max_eq_right (abs_le.mp ht).1]

theorem decode_limit (ha : 0 < a) (hk : 0 < k) (t : ℝ) :
    Tendsto (fun L => decode a k L (smear (meter a k) t)) atTop (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop |t|] with L hL
  exact (decode_recover ha hk hL).symm

/-- Dominating function for vector limits on the position domain. -/
theorem decode_dominated (ha : 0 < a) (hk : 0 < k) (hL : 0 ≤ L) (t : ℝ) :
    |decode a k L (smear (meter a k) t)| ≤ |t| := by
  rcases le_total L |t| with h|h
  · exact (decode_bound ha hk hL _).trans h
  rw [decode_recover ha hk h]

theorem decode_error (ha : 0 < a) (hk : 0 < k) (hL : 0 ≤ L) (t : ℝ) :
    |decode a k L (smear (meter a k) t) - t| = max 0 (|t| - L) := by
  rw [decode_exact ha hk hL]
  rcases le_total t (-L) with h|h
  · rw [min_eq_right (by linarith : t ≤ L),max_eq_left h,
      abs_of_nonneg (by linarith : 0 ≤ -L-t),abs_of_nonpos (by linarith : t ≤ 0),
      max_eq_right (by linarith : 0 ≤ -t-L)]
    ring
  rcases le_total t L with h'|h'
  · rw [min_eq_right h',max_eq_right h,sub_self,abs_zero,
      max_eq_left (sub_nonpos.mpr (abs_le.mpr ⟨h,h'⟩))]
  rw [min_eq_left h',max_eq_right (neg_le_self hL),abs_of_nonpos (sub_nonpos.mpr h'),
    abs_of_nonneg (hL.trans h'),max_eq_right (sub_nonneg.mpr h')]
  ring

#print axioms meter_decode
#print axioms decode_continuous
#print axioms decode_bound
#print axioms decode_exact
#print axioms decode_recover
#print axioms decode_limit
#print axioms decode_dominated
#print axioms decode_error

end ADM.Quantum.Sharp
