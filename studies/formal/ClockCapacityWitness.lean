import Formal.ClockCapacityLimit

/-!
An exact state-preserving intertwiner must supply every occupied
output energy, even if one is free to redesign the input Hamiltonian.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Capacity
open Readout Resonance Register Offset Apparatus

open Compressed Grouped
variable {I Y Z : Type} [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]
variable {q : Reference Z} {r : Reference Y} (V : Copy q r)
variable (E : Y → ℝ) (d : r.law = Monitor.paint E)
variable (B : Reservoir.Basis q.law I)

include V in
theorem uses_energy (x : Y) (p : r.state x ≠ 0) :
    ∃ i, V.map (B.vec i) x ≠ 0 := by
  have h : ∑ i, Reservoir.component B q.state i • B.vec i = q.state := by
    funext y
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul,Reservoir.component,Register.expand] using
      congrFun (B.full q.state) y
  by_contra! e
  apply p
  rw [← V.state,← h]
  simp only [map_sum,map_smul,sum_apply,Pi.smul_apply,e,smul_zero,sum_const_zero]

include V d in
theorem occupied (x : Y) (p : r.state x ≠ 0) :
    E x ∈ Set.range B.energy := by
  obtain ⟨i,k⟩ := uses_energy V B x p
  have e := congrFun (V.intertwine (B.vec i)) x
  rw [B.eigen,map_smul,d,Monitor.paint_at,Pi.smul_apply,smul_eq_mul] at e
  exact ⟨i,Complex.ofReal_injective (mul_right_cancel₀ k e)⟩

include V d in
theorem capacity (p : ∀ x, r.state x ≠ 0) :
    Fintype.card (Set.range E) ≤ Fintype.card Z := by
  let D := Reservoir.energyBasis q.herm
  have a : Set.range E ⊆ Set.range D.energy := by
    rintro _ ⟨x,rfl⟩
    exact occupied V E d D x (p x)
  have h := Fintype.card_le_of_injective (Set.inclusion a) (Set.inclusion_injective a)
  have c : Function.Surjective (Set.rangeFactorization D.energy) := by
    rintro ⟨x,y,rfl⟩
    exact ⟨y,rfl⟩
  exact h.trans ((Fintype.card_le_of_surjective _ c).trans_eq (Fintype.card_fin _))

end ClockNetwork.Capacity
