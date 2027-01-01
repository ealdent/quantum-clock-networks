import SplitRepeatVacuum

/-! # Two spatial transports of the DeWitt contraction -/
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

def twice (X Y : End) : End →ₗ[ℂ] ℂ :=
  vacuum.comp ((act X).comp (act Y))

theorem twice_eq (X Y Z : End) : twice X Y Z = vacuum (act X (act Y Z)) := rfl

def hits (a b : Cell n) : ℂ :=
  (if b = -a then 1 else 0) + (if b = a then 1 else 0)

abbrev T (a : Cell n) := (hop a).wick (Fock n)

theorem two_shifts (a b x : Cell n) (i j k l : I) :
    twice (T a) (T b)
      (((axisBlock x true i j).prod (axisBlock x true k l)).wick (Fock n)) =
      ((count n:ℂ) * hits a b) * projectC i j k l := by
  have h := W.quantum_law n Slot
  change CCR (symp n) (Fock n) at h
  rw [twice_eq,pair_action,act_mul]
  simp only [T,hop_tensor h,map_add,act_mul,vac_pp]
  have h₁ : x-b-a = x ↔ b = -a := by
    constructor
    · intro ht
      apply neg_injective
      rw [neg_neg]
      exact add_left_cancel (a:=x) (by rw [←sub_eq_add_neg,sub_eq_iff_eq_add.mp ht])
    · rintro rfl
      abel
  simp only [h₁, @eq_comm _ x (x-b-a),sub_right_inj,hits, @eq_comm _ a b]
  split_ifs <;> ring

theorem two_at (a b x : Cell n) :
    twice (T a) (T b) ((flatBlock x).wick (Fock n)) = (count n:ℂ)*hits a b * (9/2) := by
  simp only [flatBlock,Block.wick_collect,Block.wick_plus,Block.wick_scale,
    map_sum,map_add,map_smul,smul_eq_mul,two_shifts]
  rw [←proj_trace]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

theorem two_average (a b : Cell n) :
    twice (T a) (T b) ((averageFlat n).wick (Fock n)) = (count n:ℂ)*hits a b * (9/2) := by
  rw [averageFlat,Block.wick_scale,Block.wick_collect,map_smul,map_sum]
  simp only [two_at,smul_eq_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Complex.ofReal_inv]
  have he : (Fintype.card (Cell n):ℂ) = (count n:ℂ) := by
    rw [←Complex.ofReal_natCast,card_site]
  rw [he,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (count_pos _).ne')]

#print axioms twice_eq
#print axioms two_shifts
#print axioms two_at
#print axioms two_average

end ADM.Split.Repeat
