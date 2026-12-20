import Formal.ClockLampOrderPattern
import Formal.ClockPhaseCodeResidual

/-!
Retain each original label and compress only the corrective
outcomes. An exact time rule on the enlarged label set still
has all required Fourier moments, with at most 745 extra times.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrder
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
open Onset Past LampOrbit
variable {A B : Type} [Fintype A] [Fintype B] {a ε z : ℝ} {p : Pattern A (Fin 28)} {r : A → ℝ}

variable (R : Rule levels a (A ⊕ B))

theorem reduce (h : 0 < ∑ i : B, R.prob (.inr i)) :
    ∃ (Y : Type) (_ : Fintype Y) (D : Rule levels a (A ⊕ Y)),
      (∀ k, D.time (.inl k) = R.time (.inl k)) ∧
      (∀ k, D.prob (.inl k) = R.prob (.inl k)) ∧
      Fintype.card Y ≤ 745 ∧ Function.Injective (fun i => D.time (.inr i)) ∧
      ∀ i, ∃ j, D.time (.inr i) = R.time (.inr j) := by
  obtain ⟨Y,y,t,q,b,n,m,g,u,c⟩ :=
    PhaseCode.compress (u:=fun i : B => R.time (.inr i))
      (fun i => R.positive (.inr i)) h rfl a
  let s := Sum.elim (fun k => R.time (.inl k)) t
  let w := Sum.elim (fun k => R.prob (.inl k)) q
  have v (i : A ⊕ Y) : 0 < w i := by
    cases i with
    | inl k => exact R.positive (.inl k)
    | inr i => exact g i
  have x : ∑ i, w i = 1 := by
    rw [Fintype.sum_sum_type]
    simpa only [w,Sum.elim_inl,Sum.elim_inr,u] using
      (Fintype.sum_sum_type R.prob).symm.trans R.total
  have e (j : labels) : ∑ i, (w i:ℂ) * rotation (gap a j) (s i) = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [w,s,Sum.elim_inl,Sum.elim_inr,c]
    apply (Fintype.sum_sum_type (fun k => (R.prob k:ℂ)*rotation (gap a j) (R.time k))).symm.trans
    exact R.zero _ _ (ne_of_gt (mem_filter.mp (mem_sdiff.mp j.property).1).2)
  refine ⟨Y,y,⟨s,w,v,x,?_⟩,fun _ => rfl,fun _ => rfl,b,n,fun i => ?_⟩
  · intro i j z
    obtain ⟨l,d|d⟩ := all_gaps a i j z
    · rw [← d]; exact e l
    have q' := congrArg (conj : ℂ → ℂ) (e l)
    simpa only [map_sum,map_mul,Complex.conj_ofReal,flip_time,d,neg_neg,map_zero] using q'
  obtain ⟨j,l⟩ := m i
  exact ⟨j,l.symm⟩

end ClockNetwork.LampOrder
