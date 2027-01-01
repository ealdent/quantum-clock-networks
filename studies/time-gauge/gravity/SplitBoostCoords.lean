import SplitBoostFlow
import SplitCovarianceMetric

/-! # A one-parameter spatial action and the weight −5 ADM lapse -/
noncomputable section
namespace ADM.Split.Finite.GNS.Boost
open Real TorusSpace VolumeLaw Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3600
set_option maxRecDepth 3000

private def shift (t : ℝ) : R ≃+* R where
  toFun := pull (valid t) 0
  invFun := pull (valid (-t)) 0
  left_inv f := by
    apply eval_ext
    intro x
    rw [pull_eval,pull_eval,←move_add,neg_add_cancel,u_zero,move_zero]
  right_inv f := by
    apply eval_ext
    intro x
    rw [pull_eval,pull_eval,←move_add,add_neg_cancel,u_zero,move_zero]
  map_add' := map_add _
  map_mul' := pull_mul (valid t) 0

def coords (t : ℝ) : Coordinates where
  σ := shift t
  J := jacField (valid t) 0
  b := reciprocal (jacField (valid t) 0) (fun x => (jacField_pos (valid t) 0 x).ne')
  jb := mul_reciprocal _ _
  change f := by rw [mul_comm]; exact avg_transform (valid t) 0 f

theorem σ_eval (t : ℝ) (f : R) (x : Point) :
    eval x ((coords t).σ f) = eval (move (u t) 0 x) f := rfl

theorem J_eval (t : ℝ) (x : Point) :
    eval x (coords t).J = VolumeLaw.jac (u t) 0 (x 0) := rfl

theorem b_eval (t : ℝ) (x : Point) :
    eval x (coords t).b = B t (x 0) := by
  apply mul_right_cancel₀ (jac_pos (valid t) 0 (x 0)).ne'
  rw [B_jac]
  exact inv_mul_cancel₀ (jac_pos (valid t) 0 (x 0)).ne'

theorem J_pos (t : ℝ) (x : Point) : 0 < eval x (coords t).J := jacField_pos (valid t) 0 x

theorem σ_pos (t : ℝ) (f : R) (h : ∀ x, 0 < eval x f) (x : Point) :
    0 < eval x ((coords t).σ f) := by rw [σ_eval]; exact h _

theorem σ_zero (f : R) : (coords 0).σ f = f := by
  apply eval_ext
  intro x
  rw [σ_eval,u_zero,move_zero]

theorem σ_add (s t : ℝ) (f : R) :
    (coords (s+t)).σ f = (coords s).σ ((coords t).σ f) := by
  apply eval_ext
  intro x
  rw [σ_eval,σ_eval,σ_eval,move_add]

theorem J_zero : (coords 0).J = 1 := by
  apply eval_ext
  intro x
  simp [J_eval,u_zero,VolumeLaw.jac,den]

theorem J_add (s t : ℝ) :
    (coords (s+t)).J = (coords s).J * (coords s).σ (coords t).J := by
  apply eval_ext
  intro x
  rw [J_eval,map_mul,J_eval,σ_eval,J_eval,move_first,jac_add,mul_comm]

theorem b_zero : (coords 0).b = 1 := by
  apply eval_ext
  intro x
  simp [b_eval,B]

theorem b_add (s t : ℝ) :
    (coords (s+t)).b = (coords s).b * (coords s).σ (coords t).b := by
  apply eval_ext
  intro x
  rw [b_eval,map_mul,b_eval,σ_eval,b_eval,move_first,B_add]

theorem lapse_eval (t : ℝ) (f : R) (x : Point) :
    eval x ((coords t).lapse f) = B t (x 0) ^ 5 * eval (move (u t) 0 x) f := by
  rw [Coordinates.lapse,map_mul,map_pow,b_eval,σ_eval]

theorem lapse_zero (f : R) : (coords 0).lapse f = f := by
  rw [Coordinates.lapse,b_zero,one_pow,one_mul,σ_zero]

theorem lapse_add (s t : ℝ) (f : R) :
    (coords (s+t)).lapse f = (coords s).lapse ((coords t).lapse f) := by
  simp only [Coordinates.lapse,b_add,σ_add,mul_pow,map_mul,map_pow,mul_assoc]

theorem b_fixed (t : ℝ) : eval 0 (coords t).b = exp t := by
  rw [b_eval,Pi.zero_apply,B,cos_zero,mul_one,cosh_add_sinh]

theorem J_fixed (t : ℝ) : eval 0 (coords t).J = exp (-t) := by
  rw [exp_neg,← b_fixed]
  exact eq_inv_of_mul_eq_one_left (by rw [←map_mul,(coords t).jb,map_one])

/-- A fixed point with nontrivial Jacobian moves every strictly positive volume. -/
theorem moved (ρ : Volume) {t : ℝ} (ht : t ≠ 0) :
    ρ.val ≠ (coords t).J * (coords t).σ ρ.val := by
  intro e
  have h := congrArg (eval 0) e
  rw [map_mul,J_fixed,σ_eval,move_fix] at h
  have k : exp (-t) = 1 := mul_right_cancel₀ (ρ.pos 0).ne' (by rw [one_mul]; exact h.symm)
  exact ht (neg_eq_zero.mp (Real.exp_injective (k.trans exp_zero.symm)))

#print axioms coords
#print axioms σ_eval
#print axioms J_eval
#print axioms b_eval
#print axioms J_pos
#print axioms σ_pos
#print axioms σ_zero
#print axioms σ_add
#print axioms J_zero
#print axioms J_add
#print axioms b_zero
#print axioms b_add
#print axioms lapse_eval
#print axioms lapse_zero
#print axioms lapse_add
#print axioms b_fixed
#print axioms J_fixed
#print axioms moved

end ADM.Split.Finite.GNS.Boost
