import TorusGravitonJointEffects

/-! # Exact noise of the joint measurement

The weighted loss splits at the level of marginals. No independence of the
two observed channels is assumed, even on an entangled state.
-/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Joint
open AntiWick.Infinite (End)
open Sample (Hilbert ev ev_eq ev_real Positive)
open scoped InnerProductSpace ComplexConjugate
variable {K L A : End} {m : ℕ} {x : Hilbert} {y z C ε : ℝ}
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open Finset
open Sample (raw)

def scaledLoss (L : End) (m : ℕ) (x : Hilbert) (z C : ℝ) : ℝ :=
  ∑ j, (C * raw m j - z)^2 * Sample.prob L m x j

theorem scaled_loss_eq (hL : IsSelfAdjoint L) (hm : 0 < m)
    (x : Hilbert) (z C : ℝ) :
    scaledLoss L m x z C =
      ‖(C:ℂ) • L x - (z:ℂ) • x‖^2 + C^2 * ((‖x‖^2 - ‖L x‖^2) / m) := by
  by_cases h : C = 0
  · subst C
    simp only [scaledLoss,zero_mul,zero_sub,neg_sq,← Finset.mul_sum,Sample.prob_sum,
      Complex.ofReal_zero,zero_smul,norm_neg,norm_smul,Complex.norm_real,
      Real.norm_eq_abs,mul_pow,sq_abs,zero_pow (by decide : 2 ≠ 0),add_zero]
  have e : scaledLoss L m x z C = C^2 * Sample.loss L m x (z/C) := by
    unfold scaledLoss Sample.loss
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc,← mul_pow,mul_sub,mul_div_cancel₀ _ h]
  have e' : (C:ℂ) • L x - (z:ℂ) • x = (C:ℂ) • (L x - ((z/C:ℝ):ℂ) • x) := by
    rw [smul_sub,smul_smul,← Complex.ofReal_mul,mul_div_cancel₀ _ h]
  rw [e,Sample.loss_eq hL hm,e',norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,mul_add (C^2)]

/-- Sum of the two squared errors, calibrated by C on the second channel. -/
def loss (K L : End) (m : ℕ) (x : Hilbert) (y z C : ℝ) : ℝ :=
  ∑ p : Outcome m, ((raw m p.1 - y)^2 + (C * raw m p.2 - z)^2) * prob K L m x p

theorem loss_split (K L : End) (m : ℕ) (x : Hilbert) (y z C : ℝ) :
    loss K L m x y z C = Sample.loss K m x y + scaledLoss L m x z C := by
  unfold loss Sample.loss scaledLoss
  simp only [add_mul,sum_add_distrib,Fintype.sum_prod_type]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum,prob_first]
  · rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum,prob_second]

theorem loss_eq (hK : IsSelfAdjoint K) (hL : IsSelfAdjoint L) (hm : 0 < m)
    (x : Hilbert) (y z C : ℝ) :
    loss K L m x y z C =
      ‖K x - (y:ℂ) • x‖^2 + ‖(C:ℂ) • L x - (z:ℂ) • x‖^2 +
      ((‖x‖^2 - ‖K x‖^2) + C^2 * (‖x‖^2 - ‖L x‖^2)) / m := by
  rw [loss_split,Sample.loss_eq hK hm,scaled_loss_eq hL hm]
  ring

theorem loss_bound (hK : IsSelfAdjoint K) (hL : IsSelfAdjoint L) (hm : 0 < m)
    (hx : ‖x‖ = 1) (y z C : ℝ) :
    loss K L m x y z C ≤
      ‖K x - (y:ℂ) • x‖^2 + ‖(C:ℂ) • L x - (z:ℂ) • x‖^2 + (1 + C^2) / (m:ℝ) := by
  rw [loss_eq hK hL hm,hx,one_pow]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m))
  linarith only [sq_nonneg ‖K x‖,mul_nonneg (sq_nonneg C) (sq_nonneg ‖L x‖)]

#print axioms scaled_loss_eq
#print axioms loss_eq
#print axioms loss_bound

end ADM.Quantum.Osgood.Pair.Joint
