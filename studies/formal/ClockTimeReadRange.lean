import Formal.ClockTimeReadPad

/-!
On padded rows the larger column space restricts onto the smaller one. Expansion in standard basis columns gives both inclusions and avoids any invertibility assumption on the density matrix.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TimeRead
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G W : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}
variable {D E : Z → ℂ} {x y : Z} {z : ℝ}
variable {L : Form Z}
variable {k l : I} {X Y : I → Z} {U : Bool → Operator (I → Z)}
variable {K : (Z → ℂ) → Prop} {A : Finset (I → Z)}

attribute [-instance] Fintype.decidablePiFintype

variable {e : I ↪ J} {Y₀ : J → Z}


theorem row (ρ : Mat Z) (i j : Z) : op ρ (Meter.ket j) i = ρ i j := by
  simp [BinarySign.apply,Meter.ket]

omit [Fintype Z] in
theorem occupied (e : I ↪ J) (h : ρ i i ≠ 0) (Y : I → Z) :
    scale e i ρ (pad e i Y) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j b => ?_
  rw [extra i Y b]
  exact h

theorem up (e : I ↪ J) (p : ρ i i ≠ 0) (v : (I → Z) → ℂ) :
    ∃ w, ∀ X, op (plain ρ J) w (pad e i X) = op (plain ρ I) v X := by
  refine ⟨∑ Y, (v Y / scale e i ρ (pad e i Y)) • Meter.ket (pad e i Y), fun X => ?_⟩
  rw [map_sum,Finset.sum_apply,BinarySign.apply (plain ρ I)]
  apply sum_congr rfl
  intro Y _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,row,entry,← mul_assoc,
    div_mul_cancel₀ _ (occupied e p Y),show pad e i Y ∘ e = Y from funext (original e i Y),
    mul_comm]

theorem down (e : I ↪ J) (i : Z) (ρ : Mat Z) (w : (J → Z) → ℂ) :
    ∃ v, ∀ X, op (plain ρ I) v X = op (plain ρ J) w (pad e i X) := by
  refine ⟨∑ Y : J → Z, (scale e i ρ Y * w Y) • Meter.ket (Y ∘ e),fun X => ?_⟩
  rw [map_sum,Finset.sum_apply,BinarySign.apply (plain ρ J)]
  apply sum_congr rfl
  intro Y _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,row,entry]
  ring

theorem letter (h : State ρ) : ∃ i, ρ i i ≠ 0 := by
  by_contra! b
  have a : ∑ i, ρ i i = 1 := h.normalized
  simp [b] at a

end ClockNetwork.TimeRead
