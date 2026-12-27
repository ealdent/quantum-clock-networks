import Formal.ClockBatchCut

/-!
A conclusive effect that never accepts the wrong sign
also kills the restriction of every wrong product to
any specified subset of labels. Only admissible common
diagonal phases enter the averaging argument.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Batch
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

variable {s₀ : I → ℝ}

def Pattern (M : Operator (I → Z)) (F : Z → ℝ) (ρ : Mat Z) (s₀ : I → ℝ) (f : Bool) :=
  ∀ d, UnitPhases d → ∀ v, M (emit (schedule F s₀ f d) (columns ρ v)) = 0

omit [Fintype Z] in
theorem modulate (S : Finset Z) (F : Z → ℝ) (s₀ : I → ℝ) (f : Bool)
    (d : Z → ℂ) (v : I → Z → ℂ) (x : I → Z) (t : ℝ) :
    emit (schedule F s₀ f (ExchangeRead.phase (flag S) t * d)) v x =
    ToneRead.spin (count S x * t) * emit (schedule F s₀ f d) v x := by
  simp only [emit,phase,schedule,Pi.mul_apply,prod_mul_distrib,count_phase]
  ring

omit [Fintype Z] in
theorem average_cut {u : J → ℝ} (h : Epoch.Removes (counter (I:=I) S) u)
    (F : Z → ℝ) (s₀ : I → ℝ) (f : Bool) (d : Z → ℂ) (v : I → Z → ℂ) :
    (∑ k, emit (schedule F s₀ f (ExchangeRead.phase (flag S) (u k) * d)) v) =
    (Fintype.card J:ℂ) • cut S (emit (schedule F s₀ f d) v) := by
  funext x
  rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,cut]
  simp only [modulate,← sum_mul,cut_sum h]
  split <;> simp

theorem projected (h : Pattern M F ρ s₀ f) (p : UnitPhases d) (S : Finset Z) (v : I → Z → ℂ) :
    M (cut S (emit (schedule F s₀ f d) (columns ρ v))) = 0 := by
  obtain ⟨J,_,_,u,_,e⟩ := Epoch.late (counter (I:=I) S) 0
  have z := congrArg M (average_cut e F s₀ f d (columns ρ v))
  rw [map_sum,map_smul] at z
  have w (k : J) : UnitPhases (ExchangeRead.phase (flag S) (u k) * d) := by
    intro i
    rw [Pi.mul_apply,norm_mul,Epoch.unit _ _ i,p,one_mul]
  rw [sum_eq_zero (fun k _ => h _ (w k) v)] at z
  exact (smul_eq_zero.mp z.symm).resolve_left (by positivity)

theorem excluded (h : State ρ) (a : Effect M) :
    (∀ d, UnitPhases d → chance M F ρ s₀ d f = 0) ↔ Pattern M F ρ s₀ f :=
  ⟨fun v _ p => (zero h (unit _ _ _ p) a).mp (v _ p),
   fun v _ p => (zero h (unit _ _ _ p) a).mpr (v _ p)⟩

end ClockNetwork.Batch
