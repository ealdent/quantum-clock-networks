import Formal.ClockVacantEnergy
import Formal.ClockRadialRows
import Formal.ClockLayerMode

/-!
The radial write profile multiplies an arbitrary complex seed wave.
Both the norm and the energy factor through the seed mass.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable (e : (n:ZMod q) ≠ 0) (w : Wall.Index n q → ℂ)

def level (x : Rows n) := height (active x).card
def climbed (z : StateSpace n q) := (level z.2:ℂ) * fill w z

omit [NeZero q] in
theorem vacant (r : Wall.Index n q) : climbed w (Wall.atIndex r (blank _ _)) = 0 := by
  simp [climbed,Wall.atIndex,Wall.put,level,active_blank,height]

omit [NeZero q] in
theorem lawful : OrderBell.clean (climbed w) := by
  intro z h; rw [climbed,filled w _ h,mul_zero]

omit [NeZero q] in
theorem norm_sum (t : ZMod n) :
    (∑ j, (level (Circle.choose t j).val.2)^2) = normFactor n := by
  have p : 2 < n := Fact.out
  rw [grading t (fun x => (level x)^2),normFactor,squareMoment,
    Nat.sub_add_cancel (by omega : 1 ≤ n)]
  simp only [level,active_blank,card_empty,show height 0 = 0 from rfl,zero_pow (by decide : 2 ≠ 0),zero_add]
  refine sum_congr rfl fun k r => ?_
  have f (i) (hi : i ∈ range k) : height (active (rowAt t k i)).card ^ 2 = height k ^ 2 := by
    rw [Layer.count t (mem_range.mp r) (mem_range.mp hi)]
  rw [sum_congr rfl f,sum_const,card_range,nsmul_eq_mul]

include e
theorem measured : weight (climbed w) = normFactor n * weight w := by
  apply sum_layers e _ (fun a => (level a.2)^2) (fun r => Complex.normSq (w r))
  · intro z k; rw [lawful w _ k,map_zero]
  · intro c t x v
    rw [climbed,value e w c v,Complex.normSq_mul,Complex.normSq_ofReal,sq]
  exact norm_sum

omit [NeZero q] in
theorem at_seed (r : Wall.Index n q) :
    within (fixed (graph n)) (Wall.strip (climbed w) r.2) r.1 =
      chargeFactor n * Complex.normSq (w r) := by
  let u : Rows n → ℂ := fun x => climbed w (Wall.atIndex r x)
  have a : ∀ x, ¬Valid (fixed (graph n)) r.1 x → u x = 0 :=
    fun x h => lawful w _ (mt (Wall.at_iff _ e r x).mp h)
  have p : 2 < n := Fact.out
  rw [expense]
  change (∑ x, charge r.1 u x) = _
  rw [clean_expense r.1 u a,write_sum,chargeFactor]
  apply cost_all _ _ (by omega)
  intro k h i hi
  have z : u (blank _ _) = 0 := vacant w r
  have b : k < n := by omega
  rw [Layer.delta,z,sub_zero]
  change (↑(level (rowAt r.1 k i)):ℂ) * fill w (Wall.texture r.1 r.2,rowAt r.1 k i) = _
  rw [level,Layer.count r.1 b hi,value e w _ (valid ..)]

theorem paid :
    Wall.energy (fixed (graph n)) (climbed w) = chargeFactor n * weight w := by
  rw [write_only _ e _ (lawful w) (vacant w),weight,mul_sum]
  exact sum_congr rfl fun r _ => at_seed e w r

end ClockNetwork.Layer
