import Formal.ClockOrderWitness

/-!
An explicit channel can copy just the arrow pattern and discard its
environment. Every basis probability is unchanged. The calibrated
reversal signal vanishes and the Bell score falls to its sign part.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrderBell
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

open Intervention

abbrev Diagram (n : ℕ) := ZMod n → ZMod n → Bool
def diagramOf (z : StateSpace n q) : Diagram n := fun i j => decide (sees z.2 i j)

variable (u : Wave n q)
def erase (d : Diagram n) := blockOf (fun z => diagramOf z = d) u

theorem same_table (z : StateSpace n q) :
    (∑ d, Complex.normSq (erase u d z)) = Complex.normSq (u z) := by
  simp [erase,blockOf,apply_ite Complex.normSq]

theorem remains (a : clean u) (d : Diagram n) : clean (erase u d) := by
  intro z k; simp [erase,blockOf,a z k]

theorem compatible (a : clean u) (d : Diagram n) : Compatible (erase u d) := by
  have select (z : StateSpace n q) (b : erase u d z ≠ 0) :
      diagramOf z = d ∧ Wall.Legal (fixed (graph n)) z := by
    refine ⟨by by_contra r; simp [erase,blockOf,r] at b,?_⟩
    by_contra k; exact b (remains u a d z k)
  intro z y p r i j f g
  have b := select z p
  obtain ⟨t,k,h⟩ := b.2
  have e := congrFun (congrFun (b.1.trans (select y r).1.symm) j) i
  have s : sees z.2 j i := by simpa [diagramOf,g] using e
  exact (h.honest.pair i j (sees_adj f) (sees_active f) (sees_active s)).mp f s

variable [NeZero q] (S : Split n)
theorem same_signs : (∑ d, signs S (attach (erase u d))) = signs S (attach u) := by
  simp only [born]
  rw [sum_comm]
  simp only [← mul_sum,same_table]

theorem same_mass : (∑ d, weight (erase u d)) = weight u := by
  unfold weight; rw [sum_comm]; simp only [same_table]

def washed (v : Fresh.Axes) := ∑ d, Bell.score (setup S v) (attach (erase u d))

variable (e : (n:ZMod q) ≠ 0)
include e
theorem erased (a : clean u) (v : Fresh.Axes) :
    washed u S v = 2 * (v.c * signs S (attach u)) := by
  rw [washed]
  simp only [score,← mul_sum,sum_add_distrib,same_signs,mixture S e _ (remains u a)
    (compatible u a),mul_zero,add_zero]

def faded (S : Split n) (u : Wave n q) (v : Fresh.Axes) (b : ℝ) :=
  b * Bell.score (setup S v) (attach u) + (1-b) * washed u S v

theorem diluted (g : Wall.energy (fixed (graph n)) u = 0) (a : weight u = 1)
    (v : Fresh.Axes) (b : ℝ) :
    faded S u v b = 2 * (v.c * zzRate n + v.s * b * xxRate n) := by
  obtain ⟨y,t⟩ := components S e u g
  rw [faded,erased u S e ((Wall.zero _ e u).mp g).1,score,y,t,a]
  ring

end ClockNetwork.OrderBell
