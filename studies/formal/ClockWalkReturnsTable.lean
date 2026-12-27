import Formal.ClockWalkReturnsUnique

/-!
The finite defect set uses both orientations, removes the empty return and counts distinct reduced words. Choices of routes need not form a spanning tree.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkReturns
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open WalkProbe (Bit Qubit act Probe home Reduced)
open scoped Matrix ComplexConjugate
variable {V E D X : Type} {r x y : V} {a b : E} {u v : List E}
variable {F : E → D → D} {z : D} {M : E → Mat Bit} {n : ℕ}
variable {G : V → E → V → Prop}
open WalkClock

open FreeClock
variable {z₀ : Qubit}

variable {W : V → List E}
variable [Fintype V] [Fintype E]

def defects (G : V → E → V → Prop) (W : V → List E) : Finset (List E) :=
  (((univ : Finset (V × E × V)).filter fun t => G t.1 t.2.1 t.2.2).image
    fun t => reduce (circuit W t.1 t.2.1 t.2.2)).erase []

theorem member :
    u ∈ defects G W ↔ u ≠ [] ∧ ∃ x i y, G x i y ∧ reduce (circuit W x i y) = u := by
  simp [defects]

theorem include_edge (a : G x b y) (i : reduce (circuit W x b y) ≠ []) :
    reduce (circuit W x b y) ∈ defects G W :=
  member.mpr ⟨i,x,b,y,a,rfl⟩

theorem no_defects (p : Probe M n) :
    defects G W = ∅ ↔ Pass G W M home := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro h x i y g
    exact (empty_iff p).mpr (Classical.byContradiction fun j => h _ (include_edge g j))
  intro h u a
  obtain ⟨j,x,i,y,g,rfl⟩ := member.mp a
  exact j ((empty_iff p).mp (h g))

theorem at_most_one (p : Probe M n) (s : Undirected G) (w : ∀ x, Walk G r x (W x))
    (h : EvenClosed G r) : (defects G W).card ≤ 1 := by
  apply card_le_one.mpr
  intro u a v b
  obtain ⟨j,x,i,y,g,rfl⟩ := member.mp a
  obtain ⟨k,z,l,t,f,rfl⟩ := member.mp b
  exact odd_same p h (closes s w g) (closes s w f) j k

theorem nontrivial (p : Probe M n) (s : Undirected G) (h : (defects G W).card ≤ 1) :
    ∃ z : Qubit, z ≠ 0 ∧ Pass G W M z := by
  by_cases d : defects G W = ∅
  · exact ⟨home,fun b => one_ne_zero (congrFun b 0),(no_defects p).mp d⟩
  obtain ⟨u,j⟩ := nonempty_iff_ne_empty.mpr d
  obtain ⟨b,x,i,y,g,rfl⟩ := member.mp j
  have a := reverse_nonempty p b
  rw [← opposite] at a
  have v := card_le_one_iff.mp h j (include_edge (s _ _ _ g) a)
  rw [opposite W x i y] at v
  obtain ⟨z,k,e⟩ := fixed_point p b v
  refine ⟨z,k,fun x' i' y' g' => ?_⟩
  by_cases f : reduce (circuit W x' i' y') = []
  · exact trivial p f _
  rw [(product_equal p).mpr (card_le_one_iff.mp h (include_edge g' f) j)]
  exact e

end ClockNetwork.WalkReturns
