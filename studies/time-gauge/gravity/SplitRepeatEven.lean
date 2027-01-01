import SplitRepeatDouble

/-! # Exact dependence of the vacuum defect on spatial point splitting -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM
open SplitWick.Wave.Cube (scale frame Frequency side)
variable {n : ℕ}

abbrev transport (a : Cell n → ℝ) := (kernel a).wick (Fock n)

theorem with_transport (a : Cell n → ℝ) (U : End) :
    act (transport a) U = ∑ x, (a x:ℂ) • act (T x) U := by
  rw [act_flip,transport,kernel,Block.wick_collect,map_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [Block.wick_scale,map_smul,act_flip U,smul_neg,neg_neg]

theorem bilinear (a b : Cell n → ℝ) (U : End) :
    twice (transport a) (transport b) U =
      ∑ x, ∑ y, (a x:ℂ) * (b y:ℂ) * twice (T x) (T y) U := by
  rw [twice_eq,with_transport,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul,with_transport,map_sum,map_sum,smul_eq_mul,Finset.mul_sum]
  simp only [map_smul,smul_eq_mul,twice_eq,mul_assoc]

/-- The exact obstruction depends only on the even part of the stencil. -/
def noise (a : Cell n → ℝ) : ℝ := ∑ x, (a x + a (-x))^2

theorem noise_eq (a : Cell n → ℝ) : noise a = 2 * ∑ x, a x * (a (-x) + a x) := by
  have h : (∑ x, (a (-x))^2) = ∑ x, (a x)^2 :=
    Equiv.sum_comp (Equiv.neg _) (fun x => a x ^ 2)
  simp only [noise,add_sq,mul_add,Finset.sum_add_distrib,h,mul_assoc,←Finset.mul_sum,
    ←sq]
  ring

theorem noise_zero (a : Cell n → ℝ) : noise a = 0 ↔ ∀ x, a (-x) = -a x := by
  rw [noise,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ,forall_const,sq_eq_zero_iff,add_eq_zero_iff_neg_eq]
  exact forall_congr' fun _ => eq_comm

theorem kernel_square (a : Cell n → ℝ) :
    twice (transport a) (transport a) ((averageFlat n).wick (Fock n)) =
      (9/4:ℂ) * count n * noise a := by
  rw [bilinear,noise_eq]
  push_cast
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [two_average,hits,mul_add,add_mul,Finset.sum_add_distrib,
    mul_ite,mul_zero,mul_one,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  ring

#print axioms with_transport
#print axioms bilinear
#print axioms noise_eq
#print axioms noise_zero
#print axioms kernel_square

end ADM.Split.Repeat
