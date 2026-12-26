import ClockFlow.WavePair

/-! The endpoint deficit consists of a vector mismatch and a lost norm.
The test needs separation only between the two projected inputs. -/
noncomputable section
namespace ClockFlow.Waves
open Real Module Interval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s a b : ℝ}

def budget (s a : ℝ) := 1+a*sinh s^2

structure Pair (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s a b : ℝ) where
  C : Family E
  w : E
  u : E
  v : E
  rate : 0 < s
  left : 0 < a
  right : 0 < b
  unit : ‖w‖ = 1
  ul : ‖u‖^2 = a
  vr : ‖v‖^2 = b
  uw : inner ℝ u w = a
  vw : inner ℝ v w = b
  base : ∀ x, C.op x w = cosh (s*x) • w
  safe : C.safe (u - a • w)
  apart : ∀ x : ℝ, |x| ≤ 1 → inner ℝ (C.op x u) v = 0

namespace Pair
variable (p : Pair E s a b)

def remainder := budget s a • (p.w - p.v) - cosh s • p.C.op 1 p.u
def loss := ‖p.u-a • p.w‖^2 - ‖p.C.op 1 (p.u-a • p.w)‖^2

include p in
theorem pos : 0 < budget s a := by
  have u := p.left
  unfold budget
  positivity

theorem loss_nonneg : 0 ≤ p.loss := by
  have h := p.safe 0
  rw [p.C.zero] at h
  exact sub_nonneg.mpr h

theorem read (x : ℝ) : inner ℝ (p.C.op x p.u) p.w = cosh (s*x)*a := by
  rw [p.C.symm,p.base,real_inner_smul_right,p.uw]

theorem lose : p.loss = a + a^2*sinh s^2 - ‖p.C.op 1 p.u‖^2 := by
  rw [loss,norm_sub_sq_real,map_sub,map_smul,p.base,mul_one,norm_sub_sq_real,p.ul,
    real_inner_smul_right,p.uw,real_inner_smul_right,real_inner_smul_right,p.read]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,p.unit,mul_one]
  linear_combination a^2*cosh_sq s

theorem equality :
    ‖p.remainder‖^2 + cosh s^2*p.loss = budget s a * shortfall s a b := by
  have h : inner ℝ (p.w-p.v) (p.C.op 1 p.u) = cosh s*a := by
    rw [real_inner_comm,inner_sub_right,p.read,p.apart 1 (by simp),mul_one,sub_zero]
  have k : ‖p.w-p.v‖^2 = 1-b := by
    rw [norm_sub_sq_real,p.unit,p.vr,real_inner_comm,p.vw]
    ring
  rw [remainder,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,h,p.lose]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,k]
  unfold budget shortfall
  rw [cosh_sq]
  linear_combination -2*a*(1+a*sinh s^2)*cosh_sq s

include p in
theorem price : 0 ≤ shortfall s a b := by
  apply nonneg_of_mul_nonneg_right _ p.pos
  rw [← p.equality]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) p.loss_nonneg)

theorem forced (sat : shortfall s a b = 0) :
    p.remainder = 0 ∧ ∀ x : ℝ, p.C.op x (p.u - a • p.w) =
      p.C.op (1-x) (p.C.op 1 (p.u - a • p.w)) := by
  have z := p.equality
  rw [sat,mul_zero] at z
  have h := sq_pos_of_pos (cosh_pos s)
  have n := p.loss_nonneg
  have f := sq_nonneg ‖p.remainder‖
  have q : ‖p.remainder‖^2 = 0 := by linarith [mul_nonneg h.le n]
  refine ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp q),p.C.align p.safe ?_⟩
  have e : p.loss = 0 := (mul_eq_zero.mp (show cosh s^2*p.loss = 0 by linarith)).resolve_left h.ne'
  exact (sub_eq_zero.mp e).symm

end Pair
end ClockFlow.Waves
