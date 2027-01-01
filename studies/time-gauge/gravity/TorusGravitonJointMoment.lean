import TorusGravitonJointEffects

/-! # The joint detector reproduces the mixed moment of the commuting pair -/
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

/-- The raw first moment as an operator identity. -/
theorem first_operator (K : End) (hm : 0 < m) :
    ∑ k, (raw m k : ℂ) • Sample.measurement K m k = K := by
  have h : ∑ k : Fin (m+1), k.val • Sample.measurement K m k = m • Sample.yes K := by
    unfold Sample.measurement
    rw [Fin.sum_univ_eq_sum_range (fun k => k • Sample.effect K m k),Sample.first_range]
  have hi : ∑ k, Sample.measurement K m k = 1 := Sample.total K m
  have he (k : Fin (m+1)) : (raw m k : ℂ) • Sample.measurement K m k =
      (2 / (m:ℂ)) • (k.val • Sample.measurement K m k) - Sample.measurement K m k := by
    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,raw]
    push_cast
    rw [sub_smul (2 * (k.val:ℂ) / (m:ℂ)) 1 (Sample.measurement K m k),one_smul,
      mul_div_right_comm]
  simp_rw [he]
  rw [sum_sub_distrib,← smul_sum,h,hi,← Nat.cast_smul_eq_nsmul ℂ,
    Sample.yes,smul_smul,smul_smul]
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [div_mul_cancel₀ _ hm',show (2:ℂ) * ((1/2:ℝ):ℂ) = 1 by norm_num,
    one_smul,add_sub_cancel_left]

/-- On commuting inputs the product reading recovers the product operator. -/
theorem mixed_operator (K L : End) (hm : 0 < m) :
    ∑ p : Outcome m, ((raw m p.1 * raw m p.2 : ℝ) : ℂ) • measurement K L m p = K*L := by
  conv_rhs => rw [← first_operator K hm,← first_operator L hm]
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [measurement,Complex.ofReal_mul,csmul_mul,mul_csmul,smul_smul]

theorem mixed_moment (K L : End) (hm : 0 < m) (x : Hilbert) :
    ∑ p : Outcome m, (raw m p.1 * raw m p.2) * prob K L m x p = ev x (K*L) := by
  have h := congrArg (ev x) (mixed_operator K L hm)
  simpa only [prob,map_sum,ev_real] using h

#print axioms mixed_operator
#print axioms mixed_moment

end ADM.Quantum.Osgood.Pair.Joint
