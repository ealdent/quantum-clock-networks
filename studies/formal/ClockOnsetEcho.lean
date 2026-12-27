import Formal.ClockOnsetTilt

/-!
A positive distribution over at most 745 distinct earlier labels
cancels the clock phases of the target after the latter is
assigned probability 1/745.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum Storage Density
open scoped ComplexConjugate
namespace Past

structure Echo (a t : ℝ) (Y : Type) [Fintype Y] where
  time : Y → ℝ
  prob : Y → ℝ
  distinct : Function.Injective time
  positive : ∀ i, 0 < prob i
  total : ∑ i, prob i = 1
  phase : ∀ g, ∑ i, (prob i:ℂ) * rotation (gap a g) (time i) = -rotation (gap a g) t / 744

theorem echo {a : ℝ} (h : a ≠ 0) (t z : ℝ) :
    ∃ (Y : Type) (_ : Fintype Y) (D : Echo a t Y),
      Fintype.card Y ≤ 745 ∧ ∀ i, D.time i < z := by
  obtain ⟨A,f,R,q⟩ := ancient (beats a) z
  have o : 0 ∈ beats a := mem_insert_self ..
  obtain ⟨Y,m,r,u,e,s,p,v,b,c⟩ := Onset.compress (gap a) (Empty.elim : Empty → ℝ)
    R.time (tilt R t) (nonnegative R (clock_count a) t) (normalized R o t)
  refine ⟨Y,m,⟨r,u,e,p,v,?_⟩,?_,?_⟩
  · intro g
    rw [moment c]
    exact opposite R o (mem_insert_of_mem (mem_union_left _
      (mem_image.mpr ⟨g,mem_univ _,rfl⟩))) (mem_insert_of_mem (mem_union_right _
      (mem_image.mpr ⟨g,mem_univ _,rfl⟩))) (FiniteDial.nonzero h g) t
  · simpa only [FiniteDial.count,Fintype.card_ofIsEmpty,Nat.add_zero] using b
  intro i
  obtain ⟨j,k⟩ := s i
  exact k.ge.trans_lt (q j)

end Past

end ClockNetwork.Onset
