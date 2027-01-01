import GowdyArealSpeedBase

/-! # A lower bound from the two outcomes of a single Borel test

A translation carries almost all of the time amplitude from a high
probability event to its complement. Each of the two orthogonal pieces
contributes to the necessary squared displacement.
-/
noncomputable section
namespace ADM.Gowdy.ArealSpeed
open History MeasureTheory Set Filter Real ArealFree ArealCovariant ArealNested
open ArealReadout (position position_ae)
open ArealFourier (fourier fourier_shift_ae)
open scoped Topology ENNReal InnerProductSpace
set_option maxHeartbeats 820000
set_option maxRecDepth 2800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]


variable {η : ℝ} {S : Set ℝ}

theorem partition (hS : MeasurableSet S) (a : Packet E) :
    ‖event hS a‖^2 + ‖event hS.compl a‖^2 = ‖a‖^2 := by
  have h := measure_add_measure_compl (μ := law a) hS
  rw [law_univ,law_apply hS,law_apply hS.compl,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (sq_nonneg _)).mp h

/-- The loss paid in each of the two complementary events. -/
def gap (η : ℝ) := (√(1-η) - √η)^2

private theorem gap_bound {a b c d : ℝ} (hη : η ≤ 1/2)
    (hi : 1-η ≤ a^2 + b^2) (ho : c^2 + d^2 ≤ η) :
    gap η ≤ (c-a)^2 + (d-b)^2 := by
  have hcs : a*c+b*d ≤ √(a^2+b^2) * √(c^2+d^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg (a*d-b*c)]
  have hg := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith : η ≤ 1-η))
  refine (pow_le_pow_left₀ hg (sub_le_sub (Real.sqrt_le_sqrt hi)
    (Real.sqrt_le_sqrt ho)) 2).trans ?_
  nlinarith only [hcs, Real.sq_sqrt (by positivity : 0 ≤ a^2+b^2),
    Real.sq_sqrt (by positivity : 0 ≤ c^2+d^2)]

private theorem distance_gap {H : Type} [NormedAddCommGroup H]
    {a b c d : H} (hη : η ≤ 1/2)
    (hi : 1-η ≤ ‖a‖^2 + ‖b‖^2) (ho : ‖c‖^2 + ‖d‖^2 ≤ η) :
    gap η ≤ ‖c-a‖^2 + ‖d-b‖^2 := by
  have h (x y : H) : (‖x‖-‖y‖)^2 ≤ ‖x-y‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
  exact (gap_bound hη hi ho).trans (add_le_add (h _ _) (h _ _))

theorem separate (hS : MeasurableSet S) (hη : η ≤ 1/2)
    {a b c d : Packet E} (hab : ‖a‖^2 + ‖b‖^2 = 1) (hcd : ‖c‖^2 + ‖d‖^2 = 1)
    (hi : ‖event hS.compl a‖^2 + ‖event hS.compl b‖^2 ≤ η)
    (ho : ‖event hS c‖^2 + ‖event hS d‖^2 ≤ η) :
    2*gap η ≤ ‖c-a‖^2 + ‖d-b‖^2 := by
  have hab' : 1-η ≤ ‖event hS a‖^2 + ‖event hS b‖^2 := by
    linarith only [hi, hab, partition hS a, partition hS b]
  have hcd' : 1-η ≤ ‖event hS.compl c‖^2 + ‖event hS.compl d‖^2 := by
    linarith only [ho, hcd, partition hS c, partition hS d]
  have h₁ := distance_gap hη hab' ho
  have h₂ := distance_gap hη hcd' hi
  rw [norm_sub_rev, norm_sub_rev (event hS.compl b)] at h₂
  rw [← map_sub, ← map_sub] at h₁ h₂
  linarith only [h₁,h₂,partition hS (c-a),partition hS (d-b)]

theorem event_slide (hS : MeasurableSet S) (d : ℝ) (y : Packet E) :
    ‖event hS (slide d y)‖ =
    ‖event (hS.preimage (show Measurable (fun q : ℝ => q+d) from by fun_prop)) y‖ := by
  apply event_translate hS d
  filter_upwards [lift_ae (shift d) y] with l hl
  rw [slide,hl]
  filter_upwards [shift_ae d (y l)] with q hq
  exact congrArg norm hq

variable [CompleteSpace E]

theorem separation (hS : MeasurableSet S) (d : ℝ)
    (hs : (fun q : ℝ => q+d) ⁻¹' S ⊆ Sᶜ) (hη : 0 ≤ η) (hh : η ≤ 1/2)
    {x : Packet E} (hx : ‖x‖ = 1) (hp : probability x Sᶜ ≤ ENNReal.ofReal η) :
    2*gap η ≤ ‖slide d (dial true x) - dial true x‖^2 +
      ‖slide d (dial false x) - dial false x‖^2 := by
  have hu : ‖dial true x‖^2 + ‖dial false x‖^2 = 1 := by rw [dial_norm,hx,one_pow]
  refine separate hS hh hu ?_ ?_ ?_
  · rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,hu]
  · rw [probability_apply hS.compl, ENNReal.ofReal_le_ofReal_iff hη] at hp
    exact hp
  rw [event_slide,event_slide]
  have hv := (measure_mono (μ := probability x) hs).trans hp
  rw [probability_apply (hS.preimage (by fun_prop)), ENNReal.ofReal_le_ofReal_iff hη] at hv
  exact hv

theorem separated_cost (hS : MeasurableSet S) (d : ℝ)
    (hs : (fun q : ℝ => q+d) ⁻¹' S ⊆ Sᶜ) (hη : 0 ≤ η) (hh : η ≤ 1/2)
    {x : Packet E} (hx : ‖x‖ = 1) (hp : probability x Sᶜ ≤ ENNReal.ofReal η) :
    ENNReal.ofReal (2 * gap η) ≤ ENNReal.ofReal (2 * |d|) * mean x :=
  (ENNReal.ofReal_le_ofReal (separation hS d hs hη hh hx hp)).trans (mean_speed d x)

theorem resolution_extended {δ : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hh : η ≤ 1/2)
    {x : Packet E} (hx : ‖x‖ = 1)
    (hp : probability x {q | δ ≤ |q|} ≤ ENNReal.ofReal η) :
    ENNReal.ofReal (2 * gap η) ≤ ENNReal.ofReal (4 * δ) * mean x := by
  have h : (fun q : ℝ => q + 2*δ) ⁻¹' {q : ℝ | δ ≤ |q|}ᶜ ⊆ {q : ℝ | δ ≤ |q|}ᶜᶜ := by
    intro q hq
    change ¬ (δ ≤ |q + 2*δ|) at hq
    rw [compl_compl]
    exact le_trans (by linarith only [hq,le_abs_self (q+2*δ)]) (neg_le_abs q)
  have hk := separated_cost (ArealWindow.lastEvent δ).compl (2*δ) h hη hh hx
    (by rwa [compl_compl])
  rwa [abs_of_nonneg (by positivity : 0 ≤ 2*δ), show 2*(2*δ) = 4*δ by ring] at hk

#print axioms partition
#print axioms gap
#print axioms separate
#print axioms event_slide
#print axioms separation
#print axioms separated_cost
#print axioms resolution_extended

end ADM.Gowdy.ArealSpeed
