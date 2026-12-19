import Formal.ClockHeightWave
import Formal.ClockPairLimit

/-!
Copy just the side of the wall to an environment. The radial wave is
zero at every blank, so both branches together have exactly its
energy. Every basis probability is preserved.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable (e : (n:ZMod q) ≠ 0) (S : Split n) (w : Wall.Index n q → ℂ)

def part (b : Bool) (r : Wall.Index n q) := if S.side r.1 = b then w r else 0

omit [NeZero q] [Fact (2 < n)] [NeZero n] in
theorem part_mass_aux (r : Wall.Index n q) :
    (∑ b, Complex.normSq (part S w b r)) = Complex.normSq (w r) := by
  cases h : S.side r.1 <;> simp [part,h]

omit [Fact (2 < n)] in
theorem part_mass : (∑ b, weight (part S w b)) = weight w := by
  rw [weight]
  simp only [weight]
  rw [sum_comm]
  simp only [part_mass_aux]

omit [NeZero q] in
theorem side_copy (b : Bool) (z : StateSpace n q) :
    climbed (part S w b) z =
      if S.side (Wall.index z.1).1 = b then climbed w z else 0 := by
  unfold climbed fill Wall.mode part
  split_ifs <;> simp

omit [NeZero q] in
theorem diagonal (z : StateSpace n q) :
    ∑ b, Complex.normSq (climbed (part S w b) z) = Complex.normSq (climbed w z) := by
  simp [side_copy,apply_ite Complex.normSq]

include e
theorem copied_mass :
    (∑ b, weight (climbed (part S w b))) = normFactor n * weight w := by
  simp only [measured e,← mul_sum,part_mass]

theorem copied_cost : (∑ b, Wall.energy (fixed (graph n)) (climbed (part S w b))) =
    chargeFactor n * weight w := by
  simp only [paid e,← mul_sum,part_mass]

omit e in
theorem z_value :
    signs S (attach (climbed w)) = weight (climbed w) := by
  rw [born,weight]
  refine sum_congr rfl fun z _ => ?_
  by_cases k : Wall.Legal (fixed (graph n)) z
  · obtain ⟨a,x⟩ := z
    obtain ⟨t,_,v⟩ := k
    change Valid (fixed (graph n)) t x at v
    rw [parity,zz S v]
    by_cases u : x t = none
    · rw [v.unbound (track n) u]
      simp [climbed,level,active_blank,height]
    rw [if_neg u,one_mul]
  rw [lawful w _ k,map_zero,mul_zero]

theorem x_value (b : Bool) :
    overlap S (attach (climbed (part S w b))) = 0 := by
  let v := climbed (part S w b)
  rw [interference]
  refine sum_eq_zero fun z _ => ?_
  by_cases a : Wall.Legal (fixed (graph n)) z
  · obtain ⟨t,k,d⟩ := a
    have eq : z.1 = Wall.texture t (z.1 t) := Wall.recover z.1 t fun j p => by
      rw [← Wall.mem_walls,k,mem_singleton]; exact p
    by_cases g : OrderBell.available S (t,z.2)
    · have m : z.2 (go (S.side t) t) ≠ none := g
      have h : z = (Wall.texture t (z.1 t),z.2) := Prod.ext eq rfl
      rw [h,exchange _ e d (S:=S) rfl m,OrderBell.attach,if_pos rfl]
      simp only [moved,climbed,value e _ _ d,value e _ _ (reroot d m),part,other]
      cases p : S.side t <;> cases b <;> simp
    have r : ¬ live (OrderBell.reverse S (z,false)) := missed z.1 d g
    rw [dead _ _ r (lawful _),mul_zero,Complex.zero_re]
  rw [lawful _ _ a,map_zero,zero_mul,Complex.zero_re]

theorem copied_score : (∑ b, reading S (climbed (part S w b))) =
    Real.sqrt 2 * (normFactor n * weight w) := by
  simp only [reading_eq,z_value,x_value e,add_zero,← mul_sum,copied_mass e]

end ClockNetwork.Layer
