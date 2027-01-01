import GowdyVolumeUVCohWeight
import GowdyArealEnergyBase
import GowdyVolumeUVFlowCut

/-! # The same sequence of expectations on the entire direct integral -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Coherence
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
open Product (Word slot reference)
variable {f : Word ground} {b L U : ℝ}


open Product (entry entry_ket entry_le entry_inner)
variable {x y z w : Radiation} {n : ℕ}

open ArealEnergy (integrable_norm_sq integral_norm_sq)
variable {X Y Z : State}


def mass (X : State) : ℝ := ∫ k, weight k * k * ‖X k‖^2
def output (n : ℕ) (X : State) : ℝ := ∫ k, -weight k * (modeValue n (X k) (X k)).im
def read (n : ℕ) (X : State) : ℝ := output n X / mass X

theorem mass_int (X : State) : Integrable (fun k => weight k * k * ‖X k‖^2) := by
  refine (integrable_norm_sq X).mono'
    ((weight_cont.mul continuous_id).aestronglyMeasurable.mul
      (integrable_norm_sq X).aestronglyMeasurable) ?_
  refine ae_of_all _ fun k => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖X k‖)]
  exact mul_le_of_le_one_left (sq_nonneg _) (weight_le k).2.1

theorem mass_pos (hx : X ≠ 0) : 0 < mass X := by
  have hn : ∀ k, 0 ≤ weight k*k*‖X k‖^2 :=
    fun k => mul_nonneg (weight_nonneg k) (sq_nonneg _)
  refine lt_of_le_of_ne (integral_nonneg hn) fun he => hx ?_
  have ht := (integral_eq_zero_iff_of_nonneg hn (mass_int X)).mp he.symm
  apply Lp.ext
  filter_upwards [ht,k_nonzero,Lp.coeFn_zero Radiation 2 (volume : Measure ℝ)] with k hk hkn hz
  rw [hz]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hk).resolve_left (weight_pos hkn).ne'))

theorem output_meas (n : ℕ) (X : State) :
    AEStronglyMeasurable (fun k => -weight k * (modeValue n (X k) (X k)).im) volume := by
  have h : Continuous (fun x : Radiation => (modeValue n x x).im) := by
    unfold modeValue
    fun_prop
  exact weight_cont.neg.aestronglyMeasurable.mul
    (h.comp_aestronglyMeasurable (Lp.aestronglyMeasurable X))

theorem output_bound (k : ℝ) (n : ℕ) (x : Radiation) :
    ‖-weight k * (modeValue n x x).im‖ ≤ ((n:ℝ)+1)*‖x‖^2 := by
  rw [Real.norm_eq_abs,abs_mul,abs_neg]
  refine (mul_le_of_le_one_left (abs_nonneg _) (weight_le k).1).trans ?_
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [modeValue,norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_one,
    ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),sq]
  exact mul_le_mul_of_nonneg_left (probe_norm n x x) (by positivity)

theorem output_int (n : ℕ) (X : State) :
    Integrable (fun k => -weight k * (modeValue n (X k) (X k)).im) :=
  ((integrable_norm_sq X).const_mul ((n:ℝ)+1)).mono' (output_meas n X)
    (ae_of_all _ fun k => output_bound k n (X k))

#print axioms mass_int
#print axioms mass_pos
#print axioms output_meas
#print axioms output_bound
#print axioms output_int

end ADM.Gowdy.VolumeUV.Coherence
