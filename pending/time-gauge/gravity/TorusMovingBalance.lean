import TorusMovingShear

/-! # Absorbing the trace without assuming a positive gap -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Gauge Ball Coord frame)
open TorusLapse (Cap)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a ε η δ C K : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {X P B F : Tensor R} {f : R}

namespace Absorb

def cost (A : ℝ) := 1024*(A+1)^2
def rate (A : ℝ) := 1 / (512 * cost A)

variable {A x v w R t T S η : ℝ}

theorem cost_one (ha : 0 ≤ A) : 1 ≤ cost A := by
  unfold cost
  nlinarith only [ha,sq_nonneg A]

theorem rate_pos (ha : 0 ≤ A) : 0 < rate A :=
  one_div_pos.mpr (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (cost_one ha)))

theorem prelim (ha : 0 ≤ A) (hx : 0 ≤ x) (hv : 0 ≤ v) (hw : 0 ≤ w) (hy : 0 ≤ η)
    (hr : R = x + v + w) (hg : w ≤ A*x + R/2 + 2*η) :
    R^2 ≤ cost A * (x^2+v^2+η^2) := by
  have h₁ : R ≤ (A+1)*4*(x+v+η) := by
    nlinarith only [hg,hr,hx,hv,ha,mul_nonneg ha hx,mul_nonneg ha hv,mul_nonneg ha hy]
  have h₂ : (x+v+η)^2 ≤ 3*(x^2+v^2+η^2) := by
    nlinarith only [sq_nonneg (x-v),sq_nonneg (x-η),sq_nonneg (v-η)]
  have hp : 0 ≤ R := by rw [hr]; positivity
  apply (pow_le_pow_left₀ hp h₁ 2).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans
  unfold cost
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith only [sq_nonneg (A+1)]

/-- The trace bound may use an arbitrary absolute tolerance. -/
theorem balance (ha : 0 ≤ A) (hx : 0 ≤ x) (hv : 0 ≤ v) (hw : 0 ≤ w) (hy : 0 ≤ η)
    (hr : R = x + v + w) (hg : w ≤ A*x + R/2 + 2*η)
    (ht : 0 ≤ t) (htr : t ≤ rate A * R + η)
    (h : (x^2+v^2)/64 + S/2 ≤ T + t^2 + rate A * R^2) :
    (x^2+v^2+η^2)/128 + S/2 ≤ T + 3*η^2 := by
  have hcost := cost_one ha
  have he := rate_pos ha
  have he' : rate A ≤ 1 := by
    rw [rate]
    exact (div_le_iff₀ (by linarith : 0 < 512 * cost A)).mpr (by linarith)
  have h₁ : rate A * R^2 ≤ (x^2+v^2+η^2)/512 := by
    rw [rate,one_div,inv_mul_le_iff₀ (by linarith : 0 < 512 * cost A)]
    linarith only [prelim ha hx hv hw hy hr hg]
  have h₂ : t^2 ≤ 2*(rate A*R^2+η^2) := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left he.le he') (sq_nonneg R)
    nlinarith only [pow_le_pow_left₀ ht htr 2,sq_nonneg (rate A*R-η),hh]
  linarith only [h,h₁,h₂,sq_nonneg x,sq_nonneg v,sq_nonneg η]

#print axioms cost_one
#print axioms rate_pos
#print axioms prelim
#print axioms balance
end Absorb

end ADM.Quantum.Motion.Moving
