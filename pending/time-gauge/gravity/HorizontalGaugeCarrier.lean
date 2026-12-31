import HorizontalGaugeUniform
import HorizontalGaugeMark

/-! # Bounded polynomial data realizing the invariant mixed statistic -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded


def slope0 (u : ℝ) := (3/2:ℝ) * mark 1 u
def speed0 (u : ℝ) := (-3/4:ℝ) * clip u + slope0 u * mark 1 u

theorem slope0_le (u : ℝ) : |slope0 u| ≤ 3 := by
  have h := mark_bound zero_lt_one u
  rw [slope0,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2)]
  norm_num at h
  linarith

theorem mark_one (u : ℝ) : mark 1 u = u * clip u := by
  rw [mark,clip,one_mul]; ring

variable {Ω : Type} {R : Tests Ω} {U b : Ω → Data}

/-- Only four kinds of bounded test are required. The last, a function
of Y, is used in the contradiction. The first three suffice here. -/
structure Carrier (R : Tests Ω) (U b : Ω → Data) : Prop where
  inv : ∀ y, R.ok (fun z => clip (U z y)) (fun z => slope0 (U z y) * clip (U z y))
  num : ∀ y, R.ok (fun z => mark 1 (U z y)) (fun z => speed0 (U z y))
  held : ∀ y, R.ok (fun z => b z y) 0

namespace Carrier
variable (h : Carrier R U b)

include h in
theorem difference (x y : V) :
    Flat R (fun z => U z y - U z x) := by
  let q := fun z y => clip (U z y)
  let r := fun z y => slope0 (U z y)
  refine ⟨fun z => q z y*q z x,fun z => r z y+r z x,
    fun z => mul_pos (clip_bound _).1 (clip_bound _).1,
    ⟨3+3,fun z => (abs_add_le _ _).trans (add_le_add (slope0_le _) (slope0_le _))⟩,?_,?_⟩
  · exact Flat.combine (h.inv y) (h.inv x)
  apply Tests.change (Tests.sub (R.mul (h.num y) (h.inv x)) (R.mul (h.inv y) (h.num x)))
    <;> intro z <;> simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,q,r,speed0,mark_one]
    <;> ring

include h in
theorem stat_U (r : ℕ) (x v : V) (j : ℕ) :
    Flat R (fun z => stat (fun n => tape r (U z) n x v) j) := by
  have e : Built x (fun a _ => stat (fun n => tape r a n x v) j) := by
    unfold stat avg
    apply Built.mul (Built.number _)
    apply Built.sum
    intro n
    exact (invariant_U r x v n).pow 2
  exact Flat.built (B:=b) e (h.difference x) (fun y => Flat.of_zero (h.held y))

include h in
theorem stat_both (r : ℕ) (x v : V) (j : ℕ) :
    Flat R (fun z => stat (fun n => tape r (U z) n x v + tape r (b z) n x v) j) := by
  have e : Built x (fun a b => stat (fun n => tape r a n x v + tape r b n x v) j) := by
    unfold stat avg
    apply Built.mul (Built.number _)
    apply Built.sum
    intro n
    exact ((invariant_U r x v n).add (invariant_B r x v n)).pow 2
  exact Flat.built e (h.difference x) (fun y => Flat.of_zero (h.held y))

def strength (t : ℝ) := t*(1-t)

def value (U b : Ω → Data) (r : ℕ) (x v : V) (j : ℕ) (z : Ω) :=
  predict (strength (b z x)) (fun n => tape r (U z) n x v)
    (fun n => tape r (b z) n x v) j

include h in
theorem flat (r : ℕ) (x v : V) (j : ℕ) : Flat R (value U b r x v j) := by
  have ht := Flat.built (B:=b) (invariant_top r x v j) (h.difference x)
    (fun y => Flat.of_zero (h.held y))
  have hu := Flat.of_zero (h.held x)
  have hc := ((h.stat_both r x v j).sub (h.stat_U r x v j)).sub ht
  have hs := hu.mul ((Flat.number 1).sub hu)
  exact (hs.mul hc).div ((Flat.number 4).mul ((Flat.number (decay j)).add ht))
    (fun z => mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (decay_pos j)
      (stat_nonneg _ j)))

include h in
theorem marked (r : ℕ) (x v : V) (j n : ℕ) :
    Flat R (fun z => mark (decay n) (value U b r x v j z)) := by
  let f := value U b r x v j
  have ht : Flat R f := h.flat r x v j
  have he : Flat R (fun z => f z ^ 2) := by
    simp only [pow_two]
    exact ht.mul ht
  exact ht.div ((Flat.number 1).add ((Flat.number (decay n)).mul he))
    (fun z => add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (decay_pos n).le (sq_nonneg _)))

end Carrier
#print axioms Carrier.difference
#print axioms Carrier.flat
#print axioms Carrier.marked
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
