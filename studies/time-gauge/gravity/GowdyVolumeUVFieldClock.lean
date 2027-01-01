import GowdyVolumeUVFieldDecode
import GowdyVolumeUVFieldContBase
import GowdyVolumeUVCohSpin
import GowdyHistoryObservable

/-! # The field meter and the bounded geometric clock on histories -/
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
abbrev Book := Kin State
variable {X Y : Book}


theorem regular_meter (n : ℕ) : VolumeUVDirect.Regular (fun b => observable b n) := by
  intro b _ x
  exact ((observable_joint n).comp (continuous_id.prodMk continuous_const)).continuousAt

/-- The same original-field test acting on histories before reduction. -/
def meter (n : ℕ) : Op Book := direct (fun b => observable b n) (regular_meter n)

theorem meter_ae (n : ℕ) (X : Book) :
    ∀ᵐ b : ℝ, meter n X b = observable b n (X b) :=
  direct_ae (regular_meter n) X

theorem meter_back (n : ℕ) (X : Book) :
    ∀ᵐ b : ℝ, (meter n).symm X b = (observable b n).symm (X b) := by
  filter_upwards [meter_ae n ((meter n).symm X)] with b hb
  rw [LinearIsometryEquiv.apply_symm_apply] at hb
  rw [hb,LinearIsometryEquiv.symm_apply_apply]

theorem meter_comm (i j : ℕ) (X : Book) : meter i (meter j X) = meter j (meter i X) := by
  apply Lp.ext
  filter_upwards [meter_ae i (meter j X),meter_ae j X,
    meter_ae j (meter i X),meter_ae i X] with b h g l m
  rw [h,g,l,m,commute]

theorem response_abs (b : ℝ) : |(point b).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_point b)

def responseTest : Test State :=
  scalarTest (ContinuousLinearMap.id ℂ State) (fun _ => le_rfl) (fun _ _ => rfl)
    (fun b => (point b).re) response_cont response_abs

def clock : Book →L[ℂ] Book := responseTest.bounded

theorem clock_ae (X : Book) :
    ∀ᵐ b : ℝ, clock X b = ((point b).re:ℂ) • X b :=
  responseTest.ae X

theorem clock_sym (X Y : Book) : ⟪clock X,Y⟫_ℂ = ⟪X,clock Y⟫_ℂ :=
  responseTest.symmetric X Y

theorem slice_mean (b : ℝ) (x : State) :
    Tendsto (fun N => Binary.mean (observable b) N x) atTop
      (𝓝 (((point b).re:ℂ) • x)) := by
  rw [Complex.coe_smul]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun N => Binary.mean_residual (commute b) N (point b) x)
    (tendsto_iff_norm_sub_tendsto_zero.mp (strong b x))

#print axioms meter_ae
#print axioms meter_back
#print axioms meter_comm
#print axioms clock_ae
#print axioms clock_sym
#print axioms slice_mean

end ADM.Gowdy.VolumeUV.Field
