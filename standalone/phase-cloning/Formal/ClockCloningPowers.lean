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

theorem imbalance (h : 0 ≤ a) (e : Line F a) (v : center d ≠ upper d) :
    load F (center d) - load F (upper d) =
      (power F a (shiftAt d true) - power F a (shiftAt d false)) * perEntry a (upper d)^2 := by
  simp only [load,← partition,← sum_sub_distrib]
  rw [sum_comm,two_term (distinct_iff.mpr v),branch_difference h e v,
    branch_difference h e v]
  · simp only [sign,Bool.false_eq_true,if_false,if_true]
    ring
  intro s l u
  refine sum_eq_zero fun r _ => ?_
  have z : (packet (F r) s).drift a = 0 := by
    by_contra q
    exact u ((necessary h e r q).resolve_left l)
  simp only [Piece.load,Piece.cell _ h (e r s),Piece.scale,z,map_zero,mul_zero,zero_mul,
    sum_const_zero,sub_self]

theorem balanced (h : 0 ≤ a) (g : Optimal F a) :
    power F a (shiftAt d false) = power F a (shiftAt d true) := by
  by_cases v : center d = upper d
  · rw [not_ne_iff.mp (fun t => distinct_iff.mp t v)]
  have t := imbalance h (on_line h g) v
  rw [(saturated h g).1,(saturated h g).2,sub_self] at t
  exact (sub_eq_zero.mp ((mul_eq_zero.mp t.symm).resolve_right
    (pow_pos (entry_pos h (upper d)) 2).ne')).symm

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
