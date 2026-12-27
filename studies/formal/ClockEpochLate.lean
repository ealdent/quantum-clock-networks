import Formal.ClockEpochSum

/-!
A finite exact average may be placed after any lower
cutoff. This avoids assuming negative starting times or
an invariant probability distribution on the real line.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Epoch
open Readout Resonance Register Offset Apparatus Grouped

open ExchangeRead EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

def Removes (F : Z → ℝ) (u : J → ℝ) :=
  ∀ i j, F i ≠ F j → multiplier (fun k => ExchangeRead.phase F (u k)) i j = 0

omit [Fintype Z] in
theorem translated (F : Z → ℝ) {u : J → ℝ} (b : Removes F u) (t : ℝ) :
    Removes F (fun k => u k + t) := by
  intro i j h
  have g := b i j h
  unfold multiplier
  have r : ∀ v z, ExchangeRead.phase F (v + t) z =
      ExchangeRead.phase F v z * ExchangeRead.phase F t z := by
    intro v z
    rw [ExchangeRead.phase,ExchangeRead.phase,ExchangeRead.phase,mul_add,ToneRead.add]
  simp only [r,map_mul]
  have e : ∀ k, ExchangeRead.phase F (u k) i * ExchangeRead.phase F t i *
      (conj (ExchangeRead.phase F (u k) j) * conj (ExchangeRead.phase F t j)) =
      ExchangeRead.phase F (u k) i * conj (ExchangeRead.phase F (u k) j) *
      (ExchangeRead.phase F t i * conj (ExchangeRead.phase F t j)) :=
    fun _ => mul_mul_mul_comm ..
  simp only [e,← sum_mul]
  unfold multiplier at g
  rw [g,zero_mul]

theorem late (F : Z → ℝ) (c : ℝ) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (u : J → ℝ),
      (∀ k, c ≤ u k) ∧ Removes F u := by
  let u := dates F
  let t := c + ∑ k, |u k|
  refine ⟨Coins (Z × Z),inferInstance,inferInstance,fun k => u k + t,?_,
    translated F (u:=u) (fun _ _ => vanish) t⟩
  intro k
  have h : |u k| ≤ ∑ j, |u j| := single_le_sum (f:=fun j => |u j|)
    (fun _ _ => abs_nonneg _) (mem_univ k)
  unfold t;linarith [neg_le_abs (u k)]

omit [Fintype Z] in
theorem pair_law (F : Z → ℝ) (u : J → ℝ) (g : Removes (gather F) u) (x y : Z × Z)
    (e : gather F x ≠ gather F y) :
    multiplier (fun k => tag (ExchangeRead.phase F (u k))) x y = 0 := by
  simp only [collective]
  exact g x y e

end ClockNetwork.Epoch
