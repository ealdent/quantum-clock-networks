import GravFiniteRead
import GravInsertionCost

/-! # A bounded weight for comparing unbounded readings in weak limits -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
open Weight
open HalfFock (P)
open HalfFock.Variance (poly moment)
open HalfFock.Insertion (cost probeSum probeSum_poly diagonal diagonal_nonneg)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

def reading (q : ℂ[X]) (t : ℝ) := q.eval (t:ℂ)
def noise (q : ℂ[X]) (t : ℝ) : ℝ :=
  let v := HalfFock.Moments.unitLift q
  (reading (poly (HalfFock.adj v * v)) t - conj (reading q t) * reading q t).re

theorem noise_eq (q : ℂ[X]) {t : ℝ} (ht : 0 ≤ t) :
    noise q t = (diagonal (Real.sqrt t) q).re := by
  simp only [noise,reading,diagonal,HalfFock.Variance.poly_sqrt _ ht,← Complex.ofReal_pow,
    Real.sq_sqrt ht]

def denominator (q : ℂ[X]) (t : ℝ) : ℝ := 1 + ‖reading q t‖ + |noise q t|
theorem denom_ge (q : ℂ[X]) (t : ℝ) : 1 ≤ denominator q t :=
  le_trans (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _))
theorem denom_pos (q : ℂ[X]) (t : ℝ) : 0 < denominator q t := lt_of_lt_of_le zero_lt_one (denom_ge q t)

def weight (q : ℂ[X]) (t : ℝ) : ℂ := ((denominator q t:ℝ):ℂ)⁻¹

theorem weight_ne (q : ℂ[X]) (t : ℝ) : weight q t ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (denom_pos q t).ne')

theorem weight_norm (q : ℂ[X]) (t : ℝ) : ‖weight q t‖ = (denominator q t)⁻¹ := by
  rw [weight,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (denom_pos _ _)]

theorem weight_noise (q : ℂ[X]) (t : ℝ) : ‖weight q t‖^2 * noise q t ≤ 1 := by
  rw [weight_norm,inv_pow,inv_mul_le_iff₀ (pow_pos (denom_pos _ _) 2),mul_one]
  have h : noise q t ≤ denominator q t :=
    le_trans (le_abs_self _) (le_add_of_nonneg_left (by positivity))
  exact h.trans (by nlinarith [denom_ge q t])

theorem reading_cont (q : ℂ[X]) : Continuous (reading q) :=
  q.continuous.comp Complex.continuous_ofReal

theorem weight_cont (q : ℂ[X]) : Continuous (weight q) := by
  have hn : Continuous (noise q) :=
    Complex.continuous_re.comp ((reading_cont (poly (HalfFock.adj (HalfFock.Moments.unitLift q) *
      HalfFock.Moments.unitLift q))).sub ((Complex.continuous_conj.comp (reading_cont q)).mul
      (reading_cont q)))
  exact (Complex.continuous_ofReal.comp
    ((continuous_const.add (reading_cont q).norm).add hn.abs)).inv₀
      (fun t => Complex.ofReal_ne_zero.mpr (denom_pos q t).ne')

structure Mask where
  f : ℝ → ℂ
  cont : Continuous f
  bound : ∀ t, ‖f t‖ ≤ 1

def suppress (q : ℂ[X]) : Mask :=
  ⟨weight q,weight_cont q,fun t => by rw [weight_norm]; exact inv_le_one_of_one_le₀ (denom_ge q t)⟩

def attenuate (q : ℂ[X]) : Mask where
  f t := weight q t * reading q t
  cont := (weight_cont _).mul (reading_cont _)
  bound t := by
    rw [norm_mul,weight_norm,inv_mul_le_iff₀ (denom_pos _ _),mul_one,denominator]
    linarith [abs_nonneg (noise q t)]

namespace Mask
variable (m : Mask)
theorem mem (v : Space) : MemLp (fun t => m.f t • v t) 2 μ := by
  refine (Lp.memLp v).mono
    (m.cont.stronglyMeasurable.aestronglyMeasurable.smul (Lp.memLp v).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun t => ?_
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (m.bound _)

def put (v : Space) := (m.mem v).toLp _

theorem put_ae (v : Space) : ⇑(m.put v) =ᵐ[μ] fun t => m.f t • v t :=
  (m.mem v).coeFn_toLp

def linear : Space →ₗ[ℂ] Space where
  toFun := m.put
  map_add' v w := by
    apply Lp.ext
    filter_upwards [m.put_ae (v+w),Lp.coeFn_add v w,m.put_ae v,m.put_ae w,
      Lp.coeFn_add (m.put v) (m.put w)] with t a b c d e
    rw [a,b,e,Pi.add_apply,Pi.add_apply,c,d,smul_add]
  map_smul' z v := by
    apply Lp.ext
    filter_upwards [m.put_ae (z • v),Lp.coeFn_smul z v,m.put_ae v,
      Lp.coeFn_smul z (m.put v)] with t a b c d
    rw [RingHom.id_apply,a,b,d,Pi.smul_apply,Pi.smul_apply,c,smul_comm]

def act : Space →L[ℂ] Space :=
  m.linear.mkContinuous 1 (fun v => by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [m.put_ae v] with t e
    change ‖m.put v t‖ ≤ _
    rw [e,norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (m.bound _))

theorem ae_act (v : Space) : ⇑(m.act v) =ᵐ[μ] fun t => m.f t • v t := m.put_ae v
end Mask
#print axioms noise_eq
#print axioms denom_ge
#print axioms denom_pos
#print axioms weight_ne
#print axioms weight_norm
#print axioms weight_noise
#print axioms reading_cont
#print axioms weight_cont
#print axioms Mask.mem
#print axioms Mask.put_ae
#print axioms Mask.ae_act
end ADM.Quantum.GravJoint.Local
