import Formal.ClockCloningTie

/-!
The optimal squared coefficient on each branch is the same. In odd dimension the two branches label a single shift and the weights add.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

namespace Unique

theorem two_term {X : Type} [Fintype X] {x y : X} (n : x ≠ y)
    (f : X → ℝ) (g : ∀ z, z ≠ x → z ≠ y → f z = 0) :
    ∑ i, f i = f x + f y := by
  rw [← sum_subset (subset_univ ({x,y} : Finset X))]
  · rw [sum_pair n]
  intro i _ k
  simp only [mem_insert,mem_singleton,not_or] at k
  exact g i k.1 k.2

variable {F : J → Matrix3 d}

theorem balanced (h : 0 ≤ a) (g : Optimal F a) :
    power F a (shiftAt d false) = power F a (shiftAt d true) := by
  by_cases v : shiftAt d false = shiftAt d true
  · rw [v]
  have e := on_line h g
  have n := distinct_iff.mp v
  have m := (saturated h g).1.trans (saturated h g).2.symm
  have t := sub_eq_zero.mpr m
  simp only [load,← partition,← sum_sub_distrib] at t
  rw [sum_comm,two_term v,branch_difference h e n,branch_difference h e n] at t
  · have p := (pow_pos (entry_pos h (upper d)) 2).ne'
    rw [← add_mul] at t
    have l := (mul_eq_zero.mp t).resolve_right p
    simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_mul] at l
    linarith
  intro s l u
  refine sum_eq_zero fun r _ => ?_
  have z : (packet (F r) s).drift a = 0 := by
    by_contra q
    exact u ((necessary h e r q).resolve_left l)
  simp only [Piece.load,Piece.cell _ h (e r s),Piece.scale,z,map_zero,mul_zero,zero_mul,
    sum_const_zero,sub_self]

def multiplicity (s : Shift d) : ℝ :=
  (if s = shiftAt d false then 1 else 0) + (if s = shiftAt d true then 1 else 0)

theorem fixed (h : 0 ≤ a) (g : Optimal F a) (s : Shift d) :
    power F a s = multiplicity s / Cloning.peak d a := by
  rw [eq_div_iff (peak_pos h).ne']
  have p := budget h g
  have e := on_line h g
  by_cases v : shiftAt d false = shiftAt d true
  · rw [sum_eq_single_of_mem (shiftAt d true) (mem_univ _)
      (fun s _ t => dark h e (v ▸ t) t)] at p
    rw [multiplicity,v]
    split
    next k => rw [k,p];norm_num
    next k => rw [dark h e (v ▸ k) k,zero_mul,zero_add]
  rw [two_term v _ (fun _ => dark h e),balanced h g,add_mul] at p
  unfold multiplicity
  split_ifs with k j l
  · exact (v (k.symm.trans j)).elim
  · rw [k,balanced h g];linarith
  · rw [l];linarith
  rw [dark h e k l,zero_mul,zero_add]

end Unique

end ClockNetwork.Cloning
