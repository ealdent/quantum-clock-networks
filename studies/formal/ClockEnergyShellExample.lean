import Formal.ClockEnergyShellCeiling

/-!
Use the earlier two-frequency construction at ratio two.
The four local energies are now distinct. The prescribed
zero-energy sector is exactly the set of matching pairs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EnergyShell
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexConjugate
variable {X Y K Z I : Type} [Fintype X] [Fintype Y] [Fintype K] [Fintype Z] [Fintype I]
variable {T : Operator Z} {u v : Z → ℂ} {φ ψ : K → ℂ}
variable {L : X → K} {R : Y → K} {a : X → ℂ} {b : Y → ℂ}
variable {M : Operator (X × Y)} {ρ : Mat (X × Y)}
variable {A : X → ℝ} {B : Y → ℝ} {E : ℝ}
open ToneRead
variable {τ : Mat Joint} {m : ℝ} {z : Bool → ℂ}

def levels := ToneRead.energy 2
def partner (x : Site) := -levels x
def channel := ToneRead.test false

theorem distinct : Function.Injective levels := by
  rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;> norm_num [levels,ToneRead.energy]

theorem matching (i j : Site) : shell levels partner 0 (i,j) ↔ i = j := by
  change levels i + -levels j = 0 ↔ _
  rw [← sub_eq_add_neg,sub_eq_zero,distinct.eq_iff]

theorem matrix :
    totalLaw levels partner = LinearMap.toMatrix' (ToneRead.totalLaw 2) := by
  ext ⟨i,j⟩ y
  rw [totalLaw,Subsingleton.elim (@instDecidableEqProd Site Site
    (fun a b => Classical.propDecidable (a=b)) (fun a b => Classical.propDecidable (a=b)))
    (inferInstance : DecidableEq Joint),Matrix.diagonal_apply,LinearMap.toMatrix'_apply,ToneRead.value]
  by_cases h : (i,j) = y
  · simp [h.symm,energy,levels,partner,sub_eq_add_neg]
  simp [h]

theorem target (v : Joint → ℂ) :
    weight (part (shell levels partner 0) v) = weight (SeparableClock.code v) := by
  rw [weight,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp [part,matching,apply_ite Complex.normSq,SeparableClock.code]

theorem calibrated (h : State τ) (f : SeparableClock.Fits 2 τ m z) :
    leakage levels partner 0 τ = 1-m := by
  obtain ⟨v,rfl,e⟩ := trace_ensemble h
  have t := SeparableClock.waves 2 (fun _ => 1) v
  have a := (SeparableClock.unique (by norm_num) f t).1
  rw [a,leakage,spill_sum,eq_sub_iff_add_eq]
  apply Eq.trans _ e
  rw [SeparableClock.mass,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [one_mul,one_mul,← target,add_comm]
  exact partition ..

end ClockNetwork.EnergyShell
