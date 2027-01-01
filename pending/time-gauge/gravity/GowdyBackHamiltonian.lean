import GowdyBackEvolution

/-! # The integrated reconstruction rate generates the canonical evolution -/
noncomputable section
namespace ADM.Gowdy.Back
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option maxHeartbeats 1000000

namespace Polynomial
variable {ι : Type*} [Fintype ι] (B : Frame ι)

/-- Use the same ordering that occurs in the metric reconstruction. -/
def squares (c : ι → ℝ) (a : ι → Op ι) := ∑ i, c i • (a i * a i)

theorem kinetic_eq {t : ℝ} (ht : 0 < t) :
    (∑ i, B.velocity q p t i * B.velocity q p t i) =
      squares (fun _ => (t⁻¹)^2) (B.momentum q p t) := by
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [← B.canonical_velocity q p ht i,smul_mul_assoc,mul_smul_comm,smul_smul,
    smul_smul,mul_assoc,← sq t,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ ht.ne'),one_smul]

theorem potential_eq (t : ℝ) :
    (∑ i, B.rotate (B.position q p t) i * B.rotate (B.position q p t) i) =
      squares (fun i => (B.weight i)^2) (B.position q p t) := by
  rw [← Equiv.sum_comp B.partner,squares]
  apply Finset.sum_congr rfl
  intro i _
  rw [Frame.rotate,B.flip,smul_mul_assoc,mul_smul_comm,smul_smul,← sq]

theorem energy_eq {t : ℝ} (ht : 0 < t) :
    B.energyAt q p t = (t/2) •
      (squares (fun _ => (t⁻¹)^2) (B.momentum q p t) +
       squares (fun i => (B.weight i)^2) (B.position q p t)) := by
  rw [Frame.energyAt,kinetic_eq B ht,potential_eq]

private theorem square_zero (c : ι → ℝ) (a : ι → Op ι) (z : Op ι)
    (h : ∀ j, ad z (a j) = 0) : ad z (squares c a) = 0 := by
  simp only [squares,map_sum,map_smul,ad_mul,h,zero_mul,mul_zero,add_zero,smul_zero,
    Finset.sum_const_zero]

private theorem square_comm (c : ι → ℝ) (a : ι → Op ι) (z : Op ι) (i : ι) (w : ℂ)
    (hs : ad z (a i) = w • (1 : Op ι)) (ho : ∀ j, i ≠ j → ad z (a j) = 0) :
    ad z (squares c a) = w • ((2*c i) • a i) := by
  classical
  rw [squares,map_sum,Finset.sum_eq_single i]
  · rw [map_smul,ad_mul,hs,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
      ← smul_add,smul_comm (c i) w]
    congr 1
    module
  · intro j _ hji
    rw [map_smul,ad_mul,ho j hji.symm,zero_mul,mul_zero,add_zero,smul_zero]
  · simp

theorem heisenberg_q {t : ℝ} (ht : 0 < t) (i : ι) :
    ad (Complex.I • B.energyAt q p t) (B.position q p t i) = B.velocity q p t i := by
  classical
  have e : ad (B.position q p t i) (squares (fun _ => (t⁻¹)^2) (B.momentum q p t)) =
      Complex.I • ((2*(t⁻¹)^2) • B.momentum q p t i) :=
    square_comm _ _ _ i _ (by rw [qp_time B ht,if_pos rfl])
      (fun j hij => by rw [qp_time B ht,if_neg hij])
  rw [energy_eq B ht,ad_swap,ad_csmul,map_smul,map_add,e,
    square_zero _ _ _ (qq_time B t i),add_zero,smul_comm (t/2) Complex.I,
    smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg,smul_smul,
    ← B.canonical_velocity q p ht,smul_smul]
  rw [show t/2*(2*(t⁻¹)^2)*t = 1 by field_simp,one_smul]

theorem heisenberg_p {t : ℝ} (ht : 0 < t) (i : ι) :
    ad (Complex.I • B.energyAt q p t) (B.momentum q p t i) =
      (-(B.weight i)^2*t) • B.position q p t i := by
  classical
  have e : ad (B.momentum q p t i) (squares (fun j => (B.weight j)^2) (B.position q p t)) =
      (-Complex.I) • ((2*(B.weight i)^2) • B.position q p t i) :=
    square_comm _ _ _ i _ (by rw [ad_swap,qp_time B ht,if_pos rfl]; module)
      (fun j hij => by rw [ad_swap,qp_time B ht,if_neg hij.symm,neg_zero])
  rw [energy_eq B ht,ad_swap,ad_csmul,map_smul,map_add,e,
    square_zero _ _ _ (pp_time B t i),zero_add,smul_comm (t/2) (-Complex.I),
    smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  module

#print axioms energy_eq
#print axioms heisenberg_q
#print axioms heisenberg_p
end Polynomial
end ADM.Gowdy.Back
