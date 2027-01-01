import GowdyArealSpeed

/-! # The clock's first moment in the original joint momentum variables

The energy entering the resolution bound is exactly the expectation of
p²/(2 M(ℓ)). The change of variables keeps both half-lines, applies at
each scale, and also holds for infinite energy.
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

open ArealEnergy (encode side sign Branch)
open ArealHilbert (mass_pos)

theorem branch_fibre (b : Branch) (y : Kin E) :
    fibre (b.pull y) =
      ∫⁻ p in b.dst, ENNReal.ofReal (|b.g p| * ‖y p‖^2) := by
  rw [← b.image_eq, lintegral_image_eq_lintegral_abs_deriv_mul b.ms
    (fun t ht => (b.dif t ht).hasDerivWithinAt) b.left.injOn, ← lintegral_indicator b.ms]
  apply lintegral_congr_ae
  filter_upwards [b.pull_ae y] with k hk
  have h := congrFun (b.raw_norm y) k
  change ‖b.raw y k‖^2 = _ at h
  rw [hk,h]
  by_cases hmem : k ∈ b.src
  · rw [indicator_of_mem hmem,indicator_of_mem hmem,b.left hmem,smul_eq_mul,
      ← ENNReal.ofReal_mul (abs_nonneg _),mul_left_comm]
  simp [hmem]

theorem encode_fibre (σ : Bool) {m : ℝ} (hm : 0 < m) (y : Kin E) :
    fibre (encode σ m y) =
      ∫⁻ p in side σ, ENNReal.ofReal (p^2/(2*m) * ‖y p‖^2) := by
  rw [encode,dif_pos hm,branch_fibre]
  change (∫⁻ p in side σ, ENNReal.ofReal (|p^2/(2*m)| * ‖y p‖^2)) = _
  apply lintegral_congr
  intro p
  rw [abs_of_nonneg (by positivity : 0 ≤ p^2/(2*m))]

theorem encode_sum {m : ℝ} (hm : 0 < m) (y : Kin E) :
    fibre (encode true m y) + fibre (encode false m y) =
      ∫⁻ p : ℝ, ENNReal.ofReal (p^2/(2*m) * ‖y p‖^2) := by
  have ht : side true = Ioi 0 := by ext p; simp [side, sign]
  have hf : side false = Iio 0 := by ext p; simp [side, sign]
  rw [encode_fibre true hm,encode_fibre false hm,ht,hf,
    Measure.restrict_congr_set Iio_ae_eq_Iic,← compl_Ioi]
  exact lintegral_add_compl _ measurableSet_Ioi

theorem channel_cost (x : Packet E) :
    ∀ᵐ l : ℝ, fibre (channel true x l) + fibre (channel false x l) =
      ∫⁻ p : ℝ, ENNReal.ofReal (p^2/(2*mass l) * ‖x l p‖^2) := by
  filter_upwards [channel_ae true x,channel_ae false x] with l ht hf
  rw [ht,hf]
  exact encode_sum (mass_pos l) (x l)

theorem mean_momentum (x : Packet E) :
    mean x = ∫⁻ l : ℝ, ∫⁻ p : ℝ, ENNReal.ofReal (p^2/(2*mass l) * ‖x l p‖^2) := by
  rw [mean,energy,energy,← lintegral_add_left (fibre_measurable _)]
  exact lintegral_congr_ae (channel_cost x)

omit [InnerProductSpace ℂ E] in
private theorem density_ae (l : ℝ) (y : Kin E) :
    AEStronglyMeasurable (fun p : ℝ => p^2/(2*mass l) * ‖y p‖^2) (volume : Measure ℝ) :=
  (((measurable_id.pow_const 2).div_const _).mul
    ((Lp.stronglyMeasurable y).norm.measurable.pow_const 2)).aestronglyMeasurable

omit [InnerProductSpace ℂ E] in
private theorem density_nn (l : ℝ) (y : Kin E) :
    0 ≤ᶠ[ae (volume : Measure ℝ)] (fun p : ℝ => p^2/(2*mass l) * ‖y p‖^2) := by
  have h : 0 < mass l := mass_pos l
  exact ae_of_all _ fun p => mul_nonneg (by positivity : 0 ≤ p^2/(2*mass l)) (sq_nonneg _)

private theorem outer_ae (x : Packet E) :
    AEMeasurable (fun l : ℝ => ∫⁻ p : ℝ, ENNReal.ofReal (p^2/(2*mass l) * ‖x l p‖^2))
      (volume : Measure ℝ) :=
  ((fibre_measurable (channel true x)).add
    (fibre_measurable (channel false x))).aemeasurable.congr (channel_cost x)

theorem momentum_inner_integrable {x : Packet E} (hx : mean x ≠ ⊤) :
    ∀ᵐ l : ℝ, Integrable (fun p : ℝ => p^2/(2*mass l) * ‖x l p‖^2) (volume : Measure ℝ) := by
  rw [mean_momentum] at hx
  filter_upwards [ae_lt_top' (outer_ae x) hx] with l hl
  exact ⟨density_ae l (x l), (hasFiniteIntegral_iff_ofReal (density_nn l (x l))).mpr hl⟩

theorem momentum_outer_integrable {x : Packet E} (hx : mean x ≠ ⊤) :
    Integrable (fun l : ℝ => ∫ p : ℝ, p^2/(2*mass l) * ‖x l p‖^2) (volume : Measure ℝ) := by
  rw [mean_momentum] at hx
  exact (integrable_toReal_of_lintegral_ne_top (outer_ae x) hx).congr
    (ae_of_all _ fun l => (integral_eq_lintegral_of_nonneg_ae (density_nn l (x l))
      (density_ae l (x l))).symm)

theorem mean_momentum_real {x : Packet E} (hx : mean x ≠ ⊤) :
    (mean x).toReal = ∫ l : ℝ, ∫ p : ℝ, p^2/(2*mass l) * ‖x l p‖^2 := by
  rw [mean_momentum] at hx ⊢
  rw [← integral_toReal (outer_ae x) (ae_lt_top' (outer_ae x) hx)]
  exact integral_congr_ae (ae_of_all _ fun l =>
    (integral_eq_lintegral_of_nonneg_ae (density_nn l (x l)) (density_ae l (x l))).symm)

theorem resolution_momentum [CompleteSpace E] {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hh : η ≤ 1/2)
    {x : Packet E} (hx : ‖x‖ = 1) (hm : mean x ≠ ⊤)
    (hp : probability x {q | δ ≤ |q|} ≤ ENNReal.ofReal η) :
    (√(1-η)-√η)^2 ≤ 2*δ * (∫ l : ℝ, ∫ p : ℝ, p^2/(2*mass l) * ‖x l p‖^2) := by
  rw [← mean_momentum_real hm]
  exact resolution hδ hη hh hx hm hp

#print axioms branch_fibre
#print axioms encode_fibre
#print axioms encode_sum
#print axioms channel_cost
#print axioms mean_momentum
#print axioms momentum_inner_integrable
#print axioms momentum_outer_integrable
#print axioms mean_momentum_real
#print axioms resolution_momentum

end ADM.Gowdy.ArealSpeed
