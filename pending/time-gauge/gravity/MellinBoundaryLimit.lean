import MellinBoundaryChannel
import MomentRead
import ShapePowerGrade

/-! # Strong Gaussian limit of the leading polynomial Mellin approximants

The estimate is restricted to the linear scalar sector of each fixed
regular geometry. It does not assert a strong limit of nonlinear corrections. -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Wheeler HJ Retarded
open HalfFock (embed P)
open HalfFock.Oscillator (amp)
open HalfFock.Oscillator.Profile (excited state_norm excited_norm)
open ShapeTime (Regular reference)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000

variable {m c : ℝ} {z : Q}

open Filter
open scoped Topology
open Order (invariantRatio insertion)
open HalfFock.Oscillator (cosProfile sinProfile cos_eval sin_eval)

def leading (z : Q) (F : ℕ →₀ ℂ) : P :=
  F.sum fun j a => a • HalfFock.field (sigma z * region.read z invariantRatio ^ j)

theorem leading_channel (z : Q) (F : ℕ →₀ ℂ) :
    Channel (leading z F) (asComplex (sigma z) *
      F.sum (fun j a => a • asComplex (region.read z invariantRatio ^ j))) := by
  rw [Finsupp.mul_sum]
  apply Channel.sum F.support
  intro j
  dsimp only
  rw [mul_smul_comm]
  have e (f g : R) : asComplex f * asComplex g = asComplex (f*g) := by
    apply ContinuousMap.ext
    intro x
    simp only [ContinuousMap.mul_apply,asComplex_apply,map_mul,Complex.ofReal_mul]
  rw [e]
  exact (Channel.real _).smul _

theorem level_channel (m : ℝ) (hc : c ≠ 0) (hz : Regular z) :
    Channel (Moving.level m c reference z) (asComplex (sigma z) *
      exponent (alpha m (rateH c)) (region.read z invariantRatio) (ratio_pos hz)) := by
  have e : asComplex (sigma z) *
      exponent (alpha m (rateH c)) (region.read z invariantRatio) (ratio_pos hz) =
      asComplex (cosProfile (angle m (rateH c) z) * reference z) +
        Complex.I • asComplex (sinProfile (angle m (rateH c) z) * reference z) := by
    apply ContinuousMap.ext
    intro x
    rw [ContinuousMap.mul_apply,weight_eval m (Moving.rate_nonzero hc) hz,asComplex_apply,
      ← mul_assoc,← Complex.ofReal_mul,mul_div_cancel₀ _ (positive_clock z x).ne']
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
      asComplex_apply,map_mul,Complex.ofReal_mul,Complex.exp_mul_I,
      ← Complex.ofReal_cos,← Complex.ofReal_sin,cos_eval,sin_eval]
    ring
  rw [e,level_field m c hz]
  exact (Channel.real _).add ((Channel.real _).smul _)

theorem leading_coeff (m : ℝ) (z : Q) (h : R) (j : ℕ) :
    (insertion 1 j).val (fixed z (amp m • (nu z * h))) =
      (amp m : ℂ) * (HalfFock.field (sigma z * region.read z invariantRatio ^ j)).val h := by
  rw [Order.insertion_at,one_mul,Order.ratio_metric
    (y := fixed z (amp m • (nu z * h))) (z := z) rfl]
  change (avg ((g z).v * (amp m • (nu z * h)) * region.read z invariantRatio ^ j):ℂ) =
    (amp m:ℂ) * (avg (sigma z * region.read z invariantRatio ^ j * h):ℂ)
  have e : sigma z ^ 2 * (nu z * h) = sigma z * h := by
    rw [sq,mul_assoc,← mul_assoc (sigma z) (nu z),mul_comm (sigma z) (nu z),nu_sigma,one_mul]
  rw [←sigma_sq,mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,Complex.ofReal_mul,
    e,mul_right_comm (sigma z) h]

theorem leading_apply (m : ℝ) (z : Q) (F : ℕ →₀ ℂ) (h : R) :
    (amp m:ℂ) * (leading z F).val h =
      F.sum (fun j a => a * (insertion 1 j).val (fixed z (amp m • (nu z * h)))) := by
  let ev : P →ₗ[ℂ] ℂ := {
    toFun := fun p => p.val h
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change (amp m:ℂ) * ev (leading z F) = _
  rw [leading,Finsupp.sum,map_sum,Finset.mul_sum,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [map_smul,smul_eq_mul,leading_coeff,mul_left_comm]
  rfl

theorem leading_strong_of_approximates (m : ℝ) (hc : c ≠ 0) (hz : Regular z)
    {a b : ℝ} (hy : ∀ x, eval x (region.read z invariantRatio) ∈ Set.Icc a b)
    {F : ℕ → ℕ →₀ ℂ} (hF : Approximates (alpha m (rateH c)) a b F) :
    Tendsto (fun n => embed (leading z (F n))) atTop
      (𝓝 (embed (Moving.level m c reference z))) := by
  apply (level_channel m hc hz).strong (fun n => leading_channel z (F n))
  simpa only [pow_zero,mul_one,one_smul] using
    (hF.powers hy (ratio_pos hz) 0).const_mul (asComplex (sigma z))

theorem leading_strong (m : ℝ) (hc : c ≠ 0) (hz : Regular z) :
    Tendsto (fun n => embed (leading z (approximants (alpha m (rateH c)) n))) atTop
      (𝓝 (embed (Moving.level m c reference z))) := by
  obtain ⟨a,b,ha,hy⟩ := ratio_bounds hz
  exact leading_strong_of_approximates m hc hz hy (uniform _ ha)

#print axioms leading_channel
#print axioms level_channel
#print axioms leading_coeff
#print axioms leading_apply
#print axioms leading_strong_of_approximates
#print axioms leading_strong
end ADM.Quantum.Response.Mellin
