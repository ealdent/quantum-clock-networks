import Formal.ClockApparatusReference

/-!
Two test preparations have even and odd parity on the
first two flags. Every local vector on the last flag and
pointer can be inserted into either hidden configuration.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Offset
open scoped ComplexConjugate

variable (A B : Family (ZMod d) X)
def selected (s : Bool) (p : Choice d) (a b : Bool) :=
  p=(0,0) ∧ (a != b)=s
def probe (s : Bool) (v : Flag.Window d → ℂ) (t : Space d X) :=
  if selected s t.1 t.2.1.1 t.2.1.2.1 then
    amp 2 * (offsets A B).vec 0 t.2.2.1 * v (t.2.1.2.2,t.2.2.2)
  else 0

variable (s : Bool) (v w : Flag.Window d → ℂ)
theorem blocks (p : Choice d) (a b : Bool) (z : X × X) :
    Flag.part (probe A B s v) p a b z =
      if selected s p a b then (amp 2 * (offsets A B).vec 0 z) • v else 0 := by
  funext j
  simp only [Flag.part,probe]
  split <;> rfl

theorem inner_blocks (p : Choice d) (a b : Bool) :
    (∑ z, dot (Flag.part (probe A B s v) p a b z) (Flag.part (probe A B s w) p a b z)) =
      if selected s p a b then dot v w / 2 else 0 := by
  have r : ∑ z, Complex.normSq ((offsets A B).vec 0 z) = 1 := by
    apply Complex.ofReal_injective
    exact (dot_self _).symm.trans (((offsets A B).orth 0 0).trans (by simp))
  by_cases g : selected s p a b
  · have y (c : ℂ) : dot (c • v) (c • w) = (Complex.normSq c:ℂ)*dot v w := by
      rw [Selection.dot_scale_l,Selection.dot_scale_r,← mul_assoc,Complex.normSq_eq_conj_mul_self]
    simp only [blocks,if_pos g,y,map_mul,amp_unit,← sum_mul,← Complex.ofReal_sum,
      ← mul_sum,r]
    push_cast
    ring
  simp [blocks,g,dot]

theorem same : dot (probe A B s v) (probe A B s w) = dot v w := by
  rw [Flag.inner_partition]
  simp only [inner_blocks,Fintype.sum_bool,selected]
  cases s <;> simp [sum_add_distrib]

theorem different : dot (probe A B false v) (probe A B true w) = 0 := by
  rw [Flag.inner_partition]
  refine sum_eq_zero fun p _ => sum_eq_zero fun a _ => sum_eq_zero fun b _ =>
    sum_eq_zero fun z _ => ?_
  cases a <;> cases b <;> simp [blocks,selected,dot]

end ClockNetwork.Apparatus
