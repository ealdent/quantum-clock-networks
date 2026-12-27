import Formal.ClockPhaseCodeResidual

/-!
A positive correction can be confined to a separate, still earlier
part of the clock. The estimate is uniform in the cutoff.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
variable {a ε z : ℝ} {r : Fin 28 → ℝ}
open Onset Onset.Past FiniteDial

structure Patch (a p : ℝ) (r : Fin 28 → ℝ) (Y : Type) [Fintype Y] where
  time : Y → ℝ
  prob : Y → ℝ
  distinct : Function.Injective time
  positive : ∀ i, 0 < prob i
  total : ∑ i, prob i = 1 - 28*p
  before : ∀ i k, time i < r k
  cancel : ∀ g, ∑ i, (prob i:ℂ) * rotation (gap a g) (time i) =
      -(p:ℂ) * ∑ k, rotation (gap a g) (r k)

theorem patch (h : a ≠ 0) {p : ℝ} (v : 0 < p) (q : p < 1/28)
    (d : p * (28 + 745*(56*ε)) < 1) (u : 0 < ε) (m : Near a ε r) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Patch a p r Y), Fintype.card Y ≤ 745 := by
  obtain ⟨s,f⟩ := (Set.finite_range r).bddBelow
  obtain ⟨A,k,R,b⟩ := ancient (beats a) s
  obtain ⟨Y,j,t,w,l,n,o,g,c,e⟩ := PhaseCode.compress (u:=R.time) (surplus R v d u m)
    (by linarith : 0 < 1-28*p) (PhaseCode.total R p r) a
  refine ⟨Y,j,⟨t,w,n,g,c,?_,?_⟩,l⟩
  · intro i y
    obtain ⟨z,x⟩ := o i
    exact (x.ge.trans_lt (b z)).trans_le (f (Set.mem_range_self y))
  intro j
  rw [e]
  exact balance R p r (mem_insert_of_mem (mem_union_left _
    (mem_image.mpr ⟨j,mem_univ _,rfl⟩))) (mem_insert_of_mem (mem_union_right _
    (mem_image.mpr ⟨j,mem_univ _,rfl⟩))) (FiniteDial.nonzero h j)

end ClockNetwork.PhaseCode
