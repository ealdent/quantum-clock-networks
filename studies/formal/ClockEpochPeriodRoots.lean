import Formal.ClockGridRadiusLadder

/-!
A rational grid has an exact finite sample of dates in every period. Only frequencies distinct on the grid must be separated.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EpochPeriod
open Readout Resonance Register Offset Apparatus Grouped

open Real BandClock BandDetune ExchangeRead BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s c : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {d r D m n : ℕ} {A B : Fin d → ℝ} {η : ℝ}
variable {i j : Z} {M : Operator (Z × Z)}


def epoch (D : ℕ) (k : Fin m) := (D:ℝ)*k.val*BandClock.tick m
def length (D : ℕ) := 2*π*D

def Grid (F : Z → ℝ) (D m : ℕ) := ∀ i, ∃ a : Fin m, (D:ℝ)*F i = a.val

theorem inside (p : 0 < D) (c : ℝ) (k : Fin m) :
    epoch D k + c ∈ Set.Ico c (c + length D) := by
  have u : 0 < m := Nat.zero_lt_of_lt k.isLt
  have b : (k.val:ℝ) < m := by exact_mod_cast k.isLt
  have g : epoch D k < length D := by
    rw [epoch,BandClock.tick,length,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_left b (show 0 < 2*π*(D:ℝ) by positivity)]
  have l : 0 ≤ epoch D k := by unfold epoch BandClock.tick; positivity
  exact ⟨by linarith,by linarith⟩

omit [Fintype Z] in
theorem roots {a : Fin m} (u : (D:ℝ)*F i = a.val) (k : Fin m) :
    phase F (epoch D k) i = node k ^ a.val := by
  rw [character,ExchangeRead.phase,epoch,← u]
  congr 1
  ring

omit [Fintype Z] in
theorem remove (p : 0 < D) (g : Grid F D m) (c : ℝ) :
    Epoch.Removes F (fun k : Fin m => epoch D k + c) := by
  apply Epoch.translated
  intro i j u
  obtain ⟨a,x⟩ := g i
  obtain ⟨b,y⟩ := g j
  have t : b.val ≠ a.val := by
    intro e
    rw [e,← x] at y
    exact u (mul_left_cancel₀ (by positivity : (D:ℝ) ≠ 0) y.symm)
  simp only [multiplier,roots x,roots y,mul_comm _ (conj _),characters b.isLt a.isLt,if_neg t]

end ClockNetwork.EpochPeriod
