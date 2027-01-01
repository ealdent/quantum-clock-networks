import GowdyVolumeUVFieldClock

/-! # The measured mean converges strongly to multiplication by the area response -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
variable {b L U : ℝ}


open VolumeUVDirect (constLift constLift_ae constLift_mean)
variable {x y : State} {N n : ℕ}

open Coherence (scalarTest Test)
variable {X Y : Book}


theorem meter_part (n : ℕ) (X : Book) :
    ∀ᵐ b : ℝ, Binary.part (meter n) X b = Binary.part (observable b n) (X b) := by
  simp only [Binary.part_apply]
  filter_upwards [meter_ae n X,meter_back n X,
    Lp.coeFn_smul (1/2:ℝ) (meter n X + (meter n).symm X),
    Lp.coeFn_add (meter n X) ((meter n).symm X)] with b h g l m
  rw [l,Pi.smul_apply,m,Pi.add_apply,h,g]

theorem meter_sum (N : ℕ) (X : Book) :
    ∀ᵐ b : ℝ, (∑ n ∈ Finset.range N, Binary.part (meter n) X : Book) b =
      ∑ n ∈ Finset.range N, Binary.part (observable b n) (X b) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Lp.coeFn_zero State 2 (volume : Measure ℝ)
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    filter_upwards [ih, meter_part N X, Lp.coeFn_add
      (∑ n ∈ Finset.range N, Binary.part (meter n) X) (Binary.part (meter N) X)] with b h g l
    rw [l,Pi.add_apply,h,g]

theorem meter_mean (N : ℕ) (X : Book) :
    ∀ᵐ b : ℝ, Binary.mean meter N X b = Binary.mean (observable b) N (X b) := by
  simp only [Binary.mean,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply]
  filter_upwards [meter_sum N X,Lp.coeFn_smul (N:ℝ)⁻¹
    (∑ n ∈ Finset.range N, Binary.part (meter n) X)] with b h g
  rw [g,Pi.smul_apply,h]

/-- The limiting observable is a multiplication operator on the clock label. -/
theorem meter_limit (X : Book) :
    Tendsto (fun N => Binary.mean meter N X) atTop (𝓝 (clock X)) := by
  refine VolumeProp.dominated
    (f := fun N b => Binary.mean (observable b) N (X b))
    (g := fun b => ((point b).re:ℂ) • X b)
    (fun N => meter_mean N X) (clock_ae X)
    (ae_of_all _ fun b => slice_mean b (X b))
    ((ArealEnergy.integrable_norm_sq X).const_mul (2^2)) ?_
  refine Eventually.of_forall fun N => ae_of_all _ fun b => ?_
  simp only [← mul_pow,Complex.coe_smul]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((Binary.mean_residual (commute b) N (point b) (X b)).trans (residual_le b N (X b))) 2

def Compatible (T : Book →L[ℂ] Book) : Prop :=
  ∀ n X, T (meter n X) = meter n (T X)

variable {T : Book →L[ℂ] Book}

theorem Compatible.back (h : Compatible T) (n : ℕ) (X : Book) :
    T ((meter n).symm X) = (meter n).symm (T X) := by
  apply (meter n).injective
  rw [← h,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

theorem Compatible.mean (h : Compatible T) (N : ℕ) (X : Book) :
    T (Binary.mean meter N X) = Binary.mean meter N (T X) := by
  simp only [Binary.mean_apply,map_sum,map_add,← Complex.coe_smul,map_smul,h.back,h _ _]

theorem Compatible.clock (h : Compatible T) (X : Book) :
    T (clock X) = clock (T X) :=
  tendsto_nhds_unique ((T.continuous.continuousAt.tendsto.comp (meter_limit X)).congr
    (fun n => h.mean n X)) (meter_limit _)

#print axioms meter_part
#print axioms meter_sum
#print axioms meter_mean
#print axioms meter_limit
#print axioms Compatible.back
#print axioms Compatible.mean
#print axioms Compatible.clock

end ADM.Gowdy.VolumeUV.Field
