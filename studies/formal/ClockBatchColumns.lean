import Formal.ClockBatchProduct

/-!
A zero event on the product matrix is equivalent to
annihilating every product of vectors from the individual
ranges, with the prescribed phases. The columns need
not be pure states or normalized vectors.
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

def columns (ρ : Mat Z) (v : I → Z → ℂ) : I → Z → ℂ := fun k => op ρ (v k)
def col (ρ : Mat Z) (y : I → Z) : I → Z → ℂ := fun k i => ρ i (y k)

omit [Fintype Z] in
theorem entry (ρ : Mat Z) (p : I → Z → ℂ) (y : I → Z) :
    (fun x => input ρ p x y) = conj (phase p y) • emit p (col ρ y) := by
  funext x
  change phase p x * plain ρ I x y * conj (phase p y) =
    conj (phase p y) * (phase p x * plain ρ I x y)
  rw [mul_comm]

theorem expansion (p : I → Z → ℂ) (v : I → Z → ℂ) (ρ : Mat Z) :
    emit p (columns ρ v) = ∑ y : I → Z, tensor v y • emit p (col ρ y) := by
  funext x
  simp only [emit,columns,tensor,BinarySign.apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,col,Fintype.prod_sum,prod_mul_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype I] in
theorem special (ρ : Mat Z) (y : I → Z) :
    columns ρ (fun k => Meter.ket (y k)) = col ρ y := by
  funext k i
  simp [columns,BinarySign.apply,col,Meter.ket]

theorem support (g : Unit p) :
    Kills M (input ρ p) ↔ ∀ v, M (emit p (columns ρ v)) = 0 := by
  constructor
  · intro a v
    rw [expansion,map_sum]
    apply sum_eq_zero
    intro y _
    have b := a y
    rw [entry,map_smul] at b
    have u : conj (phase p y) ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [Complex.norm_conj,norm g];exact one_ne_zero
    rw [map_smul,(smul_eq_zero.mp b).resolve_left u,smul_zero]
  intro a y
  rw [entry,map_smul,← special,a,smul_zero]

theorem zero (h : State ρ) (g : Unit p) (a : Effect M) :
    probability M (input ρ p) = 0 ↔ ∀ v, M (emit p (columns ρ v)) = 0 :=
  (kills (prepared h g).positive a).trans (support g)

end ClockNetwork.Batch
