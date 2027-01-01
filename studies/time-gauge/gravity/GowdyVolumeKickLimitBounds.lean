import GowdyVolumeKickLimitScalar
import GowdyVolumeAccelPacket

/-! # Uniform acceleration control for affine exponential models

The derivative of either a lattice interaction or its acceleration
numerator is a bounded coefficient times the operator difference between
log areas one and zero. Local commutator bounds hold for both differences. -/
noncomputable section
namespace ADM.Gowdy.VolumeKickLimit
open Filter Set VolumeProp VolumeAccel
open VolumePhase (μ)
open VolumeSites (Control CellControl Distant)
open VolumeInfluence (comm)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400

def coeff (t : ℝ) := (2 * Real.exp t ^ 2) / (Real.exp 1 ^ 2 - 1)

theorem coeff_bound {t : ℝ} (ht : t ≤ 1) : |coeff t| ≤ coeff 1 := by
  have hd : 0 < Real.exp 1 ^ 2 - 1 :=
    sub_pos.mpr (one_lt_pow₀ (Real.one_lt_exp_iff.mpr one_pos) (by decide))
  rw [coeff,coeff,abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht) _) (by positivity)) hd.le

private theorem affine_rate {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → G} {a b : G} (hs : ∀ t, F t = a + Real.exp t ^ 2 • b) (t : ℝ) :
    HasDerivAt F (coeff t • (F 1 - F 0)) t := by
  have hd : Real.exp 1 ^ 2 - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ (Real.one_lt_exp_iff.mpr one_pos) (by decide)).ne'
  rw [hs 1,hs 0,Real.exp_zero,one_pow,add_sub_add_left_eq_sub,← sub_smul,
    coeff,smul_smul,div_mul_cancel₀ _ hd,funext hs]
  refine ((hasDerivAt_const t a).add
    (((Real.hasDerivAt_exp t).pow 2).smul_const b)).congr_deriv ?_
  rw [zero_add]
  congr 1
  norm_num
  ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A : Model E} {N : ℕ} [NeZero N]

/-- Intensive polynomial and momentum-drift commutator estimates before
dividing by the number of spatial sites squared. -/
def Bounds (A : Model E) (N : ℕ) (B P d : ℝ) : Prop :=
  ∀ r ≤ 1, ∀ t ≤ 1,
    Control (ham A N r) d (A.C t) ((N:ℝ)^2 * B) ∧
    Control (ham A N r) d (bracket (A.P t) (A.C t)) ((N:ℝ)^2 * P)

def bound (B P : ℝ) := coeff 1 * (B+B) + P

def accelerationBound (B P d : ℝ) :=
  coeff 1 * (bound B P + bound B P) + bound B P * d

variable {B P d : ℝ} (S : Expansion A)

omit [NeZero N] in
include S in
theorem Bounds.numerator_control (hb : Bounds A N B P d) {r t : ℝ} (hr : r ≤ 1)
    (ht : t ≤ 1) :
    Control (ham A N r) d (numerator A t) ((N:ℝ)^2 * bound B P) := by
  have hc := (((hb r hr 1 le_rfl).1.sub
    (hb r hr 0 zero_le_one).1).smul (coeff_bound ht)).add (hb r hr t ht).2
  rw [numerator,(affine_rate S.split t).deriv,bound]
  convert hc using 1
  ring

include S in
theorem Bounds.second (hb : Bounds A N B P d) (v : E) (hv : ‖v‖ = 1) :
    Second (μ A v N) (accelerationBound B P d) := by
  let u := fun t => U A N 0 t v
  have hd (t : ℝ) : HasDerivAt (μ A v N)
      (mean (numerator A t) (u t) / (N:ℝ)^2) t :=
    (fibre_rate A N 0 t v (S.derivative t).differentiableAt).div_const _
  have he : deriv (μ A v N) = fun t => mean (numerator A t) (u t) / (N:ℝ)^2 :=
    funext fun t => (hd t).deriv
  intro t ht
  let Y := ham A N t
  let F := numerator A t
  let D := coeff t • (numerator A 1 - numerator A 0)
  have hu : HasDerivAt u ((-Complex.I) • (Y (u t) + 0)) t := by
    rw [add_zero]
    exact VolumeProp.derivative A N 0 t v
  have hh : HasDerivAt (deriv (μ A v N))
      (mean (D + bracket Y F) (u t) / (N:ℝ)^2) t := by
    rw [he]
    exact (mean_derivative (ham_sa A N t) (S.numerator_sa t)
      (affine_rate S.numerator_eq t) hu
      (by rw [inner_zero_left,inner_zero_right])).div_const _
  refine ⟨(hd t).differentiableAt,hh.differentiableAt,?_⟩
  have hc := (((hb.numerator_control S ht le_rfl).sub
    (hb.numerator_control S ht zero_le_one)).smul (coeff_bound ht)).norm
  have hf : ‖bracket Y F‖ ≤ ((N:ℝ)^2 * bound B P)*d := by
    rw [bracket,norm_smul,Complex.norm_I,one_mul,norm_sub_rev]
    exact (hb.numerator_control S ht ht).error
  have hs : ‖D + bracket Y F‖ ≤ (N:ℝ)^2 * accelerationBound B P d := by
    refine (norm_add_le _ _).trans ((add_le_add hc hf).trans_eq ?_)
    unfold accelerationBound
    ring
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hw : ‖u t‖ = 1 := ((U A N 0 t).norm_map v).trans hv
  rw [hh.deriv,abs_div,abs_of_nonneg (sq_nonneg (N:ℝ)),div_le_iff₀ (by positivity),
    mul_comm (accelerationBound _ _ _)]
  simpa only [hw,one_pow,mul_one,Real.norm_eq_abs] using mean_bound _ (u t) hs

#print axioms coeff
#print axioms coeff_bound
#print axioms Bounds
#print axioms bound
#print axioms accelerationBound
#print axioms Bounds.numerator_control
#print axioms Bounds.second

end ADM.Gowdy.VolumeKickLimit
