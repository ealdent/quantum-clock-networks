import ModularTime.AreaDateRange
import ModularTime.AreaDateFiber

/-! Across the measured radius use a first moment of cost, but a second
moment for the change of the transported state and for the boundary terms. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

open MeasureTheory

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} [IsProbabilityMeasure μ]
   {u d b j e : ι → ℝ} {B J E p : ℝ}

theorem mean_from_square (hu : Integrable u μ) (hs : Integrable (fun i => u i ^ 2) μ)
    (hb : 0 ≤ B) (he : (∫ i, u i ^ 2 ∂μ) ≤ B^2) : (∫ i, u i ∂μ) ≤ B := by
  let c := ∫ i, u i ∂μ
  have ht : (∫ i, 2*c*u i ∂μ) ≤ ∫ i, u i^2+c^2 ∂μ := by
    apply integral_mono (hu.const_mul _) (hs.add (integrable_const _))
    intro i
    change 2*c*u i ≤ u i^2+c^2
    linarith only [sq_nonneg (u i-c)]
  rw [integral_const_mul,integral_add hs (integrable_const _),
    integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at ht
  apply le_of_sq_le_sq _ hb
  dsimp [c] at ht
  linarith only [ht,he]

structure Block (μ : Measure ι) (d b j e : ι → ℝ) (B J E p : ℝ) : Prop where
  d_int : Integrable d μ
  b_int : Integrable b μ
  j_int : Integrable j μ
  e_int : Integrable e μ
  b_sq : Integrable (fun i => b i ^ 2) μ
  j_sq : Integrable (fun i => j i ^ 2) μ
  nonneg : ∀ᵐ i ∂μ, 0 ≤ d i
  rate : 0 ≤ p
  speed : 0 ≤ B
  endpoint : 0 ≤ J
  departure : (∫ i, b i ^ 2 ∂μ) ≤ B^2
  edges : (∫ i, j i ^ 2 ∂μ) ≤ J^2
  price : (∫ i, p*e i ∂μ) ≤ E
  point : ∀ᵐ i ∂μ, d i ≤ b i+j i+p*e i/4

theorem Block.mean (h : Block μ d b j e B J E p) :
    (∫ i, d i ∂μ) ≤ B+E/4+J := by
  have hb := mean_from_square h.b_int h.b_sq h.speed h.departure
  have hj := mean_from_square h.j_int h.j_sq h.endpoint h.edges
  have he : (∫ i, d i ∂μ) ≤ ∫ i, b i+j i+p*e i/4 ∂μ :=
    integral_mono_ae h.d_int ((h.b_int.add h.j_int).add ((h.e_int.const_mul p).div_const 4)) h.point
  have hi : Integrable (fun i => b i+j i) μ := h.b_int.add h.j_int
  rw [integral_add hi ((h.e_int.const_mul p).div_const 4),integral_add h.b_int h.j_int,
    integral_div] at he
  linarith only [he,hb,hj,h.price]

theorem Block.success (h : Block μ d b j e B J E p) {x τ : ℝ} {P : ι → ℝ}
    (ht : 0 ≤ τ) (hx : x ∈ interiorBand) (hp : Integrable P μ)
    (hc : ∀ᵐ i ∂μ, Trial (P i) (τ*d i)) :
    (∫ i, P i ∂μ) ≤ lineAt x (τ*(B+E/4+J)) := by
  refine trial_mean hx ?_ hp (h.d_int.const_mul τ) ?_
  · filter_upwards [hc,h.nonneg] with i hi hd
    exact ⟨hi,mul_nonneg ht hd⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.mean ht

end ModularTime.Gowdy.HistoryReader.Date
