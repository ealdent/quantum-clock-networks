import ClockFlow.BellOverlap

/-! Normalize by the qudit dimension. -/
noncomputable section
namespace ClockFlow.Broadcast
open Finset Module
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype D] [DecidableEq D]
variable {R U V : Block D E} {P Q : End ℝ E} {r : ℝ}

def test (R U : Block D E) := (Fintype.card D : ℝ)⁻¹ • bell R U

structure Clip (P : End ℝ E) : Prop where
  idem : P * P = P
  symm : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y)

theorem project [Nonempty D] (u : Apart R U) : Clip (test R U) := by
  have p : 0 < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · unfold test
    rw [smul_mul_assoc,mul_smul_comm,square u,inv_smul_smul₀ p.ne']
  intro x y
  rw [test,LinearMap.smul_apply,LinearMap.smul_apply,real_inner_smul_left,
    real_inner_smul_right,dual u]

theorem overlap (u : Apart R U) (v : Apart R V) (z : Apart U V) :
    test R U * test R V * test R U =
      ((Fintype.card D : ℝ)⁻¹)^2 • test R U := by
  unfold test
  simp only [smul_mul_assoc,mul_smul_comm,one_copy u v z,pow_two,smul_smul]
  rw [mul_assoc]

theorem Clip.value (p : Clip P) (x : E) : inner ℝ x (P x)=‖P x‖^2 := by
  rw [← real_inner_self_eq_norm_sq (P x),p.symm,← End.mul_apply,p.idem]

theorem Clip.range (p : Clip P) (x y : E) : inner ℝ (P x) y = inner ℝ (P x) (P y) := by
  rw [p.symm,p.symm x (P y),← End.mul_apply,p.idem]

theorem contract (p : Clip P) (x : E) : ‖P x‖ ≤ ‖x‖ := by
  have h := real_inner_le_norm x (P x)
  rw [p.value] at h
  nlinarith [norm_nonneg x,norm_nonneg (P x)]

theorem project_cross (p : Clip P) (q : Clip Q)
    (h : P * Q * P = r^2 • P) (a : 0 ≤ r) (x : E) :
    ‖Q (P x)‖ = r * ‖P x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg a (norm_nonneg _)),← q.value,
    p.symm,← End.mul_apply,← End.mul_apply,h,LinearMap.smul_apply,real_inner_smul_right,
    p.value,mul_pow]

theorem pair (p : Clip P) (q : Clip Q)
    (h : P * Q * P = r^2 • P) (a : 0 ≤ r) (x : E) :
    inner ℝ (P x) (Q x) ≤ r*(‖P x‖^2+‖Q x‖^2)/2 := by
  rw [real_inner_comm,q.range]
  have t := real_inner_le_norm (Q x) (Q (P x))
  rw [project_cross p q h a] at t
  nlinarith [mul_nonneg a (sq_nonneg (‖P x‖-‖Q x‖))]

end ClockFlow.Broadcast
