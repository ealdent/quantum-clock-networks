import Formal.ClockPointerUnique

/-!
For the adjacent-site protocol all nine pairs of reports agree
across the original ground space. There is no hidden dependence
on a choice of ray when one changes a setting field.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Token Circle OrderBell EdgeBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
variable (u : Wave n q) (e : (n:ZMod q) ≠ 0)
variable (g : Wall.energy (fixed (graph n)) u = 0) (w : weight u = 1)
variable (v : Directions) (i : ZMod n)
include e g w

theorem mean (r k : Bool) :
    Bell.avg (Bell.test (observable r i v k)) u =
    picturesSum (diag r i v k) / volume n := by
  obtain ⟨h,p⟩ := (Wall.zero _ e u).mp g
  rw [← marginal_law u e p h w (diag r i v k),Bell.avg,Readout.dot,Complex.re_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases a : u z = 0
  · simp [a]
  have d : Wall.Legal (fixed (graph n)) z := by by_contra b; exact a (h _ b)
  have f : (off r i v k z.2:ℂ) * u (act r i z) = 0 := by
    by_cases t : eligible r z.2 i
    · rw [solo (u:=u) h d t,mul_zero]
    simp [off,t]
  change (conj (u z) * (observable r i v k).op u z).re = _
  simp only [Bell.Block.value,observable,f,add_zero]
  rw [mul_left_comm,mul_comm (conj _),Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]

theorem pair_mean (k l : Bool) :
    Bell.corr (protocol i v) u k l =
    picturesSum (fun x => cell i v 1 x k l) / volume n := by
  obtain ⟨a,p⟩ := (Wall.zero _ e u).mp g
  rw [EdgeBell.correlation i v u 1 a (EdgeBell.ground i u e a p)]
  exact marginal_law u e p a w (fun x => cell i v 1 x k l)

theorem sectors (z : Wave n q) (d : Wall.energy (fixed (graph n)) z = 0) (a : weight z = 1)
    (r s : Ket Bool) (k l : Bool) (x y : Reply) :
    law (protocol i v) r s u k l x y = law (protocol i v) r s z k l x y := by
  apply same_law
  · rw [w,a]
  · exact (mean u e g w v i false k).trans (mean z e d a v i false k).symm
  · exact (mean u e g w v (i+1) true l).trans (mean z e d a v (i+1) true l).symm
  exact (pair_mean u e g w v i k l).trans (pair_mean z e d a v i k l).symm

end ClockNetwork.Notebook
