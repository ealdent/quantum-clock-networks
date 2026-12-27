import Formal.ClockOffsetUpperWalk

/-!
On the upper branch both private sources are charged.
Use a nonzero vector perpendicular to each requested
source, then alternate signs on successive words.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate

variable (A B : Family (ZMod d) X) (φ ψ : Source d) (u : Space d X → ℂ)

theorem penalty_bound (h : weight φ = 1) (k : weight ψ = 1) (q : Top) :
    energy A B φ ψ u ≤ q.level * weight u := by
  have l := add_le_add (add_le_add (le_refl (cost A B u)) (source_bound true φ u h))
    (source_bound false ψ u k)
  refine l.trans ?_
  rw [mass_split,cost,← sum_add_distrib,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun p _ => upper_walk A B p (row u p) q

theorem perpendicular_exists (hd : 2 ≤ d) :
    ∃ w : Source d, dot φ w = 0 ∧ 0 < weight w := by
  letI : Fact (1 < d) := ⟨hd⟩
  by_cases h : φ 0 = 0
  · exact ⟨Meter.ket 0,by simp [dot,Meter.ket,h],by rw [ket_unit];norm_num⟩
  let v : Source d := conj (φ 0) • Meter.ket 1 - conj (φ 1) • Meter.ket 0
  refine ⟨v,?_,?_⟩
  · simp only [v,Selection.dot_sub_r,Selection.dot_scale_r]
    simp [dot,Meter.ket,mul_comm]
  refine lt_of_le_of_ne (weight_nn _) ?_
  intro e
  have k := congrFun ((Selection.weight_zero v).mp e.symm) 1
  simp [v,Meter.ket,h] at k

namespace Top
def height (q : Top) : Flags → ℝ
  | (false,false,false) => q.r
  | (true,false,false) => -q.a
  | (false,true,false) => -q.a
  | (true,true,false) => q.c
  | (true,true,true) => -q.e
  | _ => 0
def size (q : Top) := q.r^2+2*q.a^2+q.c^2+q.e^2
theorem nonzero (q : Top) : 0 < q.size := by
  have := q.root_pos
  unfold size;positivity
end Top

variable (q : Top) (v : Device d X → ℂ) (p : Choice d)
def alternating (l : Flags) := (q.height l:ℂ) • carry A B p l v
def highState (z : Policy d) (t : Space d X) := z t.1 * alternating A B q v t.1 t.2.1 t.2.2
theorem high_row (z : Policy d) :
    row (highState A B q v z) p = z p • alternating A B q v p := rfl

end ClockNetwork.Offset
