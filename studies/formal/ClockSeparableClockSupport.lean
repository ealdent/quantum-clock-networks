import Formal.ClockSeparableClockBlend

/-!
The constructed density matrices have coherence only between
matching pairs. This suffices for stationarity at every ratio.
The diagonal row and column marginals control all local tests.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SeparableClock
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead BinaryStates Selection Witness DualTone ClockTrials
open scoped ComplexConjugate
variable {r s u β t δ ε : ℝ} {p q n : ℕ} {f j : Bool}
variable {I : Type} [Fintype I] {ρ : Mat Joint}
variable {w : I → ℝ} {v : I → Joint → ℂ} {m : ℝ} {z : Bool → ℂ}
variable {a b : Site → ℂ} {σ : I → Mat Joint}

def Masked (ρ : Mat Joint) : Prop :=
  ∀ i j k l, ρ (i,j) (k,l) ≠ 0 → (i = j ∧ k = l) ∨ (i = k ∧ j = l)
def Flat (ρ : Mat Joint) : Prop :=
  ∀ i, (∑ j, ρ (i,j) (i,j)) = 1/4 ∧ (∑ j, ρ (j,i) (j,i)) = 1/4
def Quiet (ρ : Mat Joint) : Prop :=
  ∀ M : Operator Site, BinaryStates.probability (joined M 0) ρ = mixed M ∧
    BinaryStates.probability (joined 0 M) ρ = mixed M

theorem stationary (g : Masked ρ) (r : ℝ) :
    Commute (LinearMap.toMatrix' (totalLaw r)) ρ := by
  have h : LinearMap.toMatrix' (totalLaw r) =
      Matrix.diagonal (fun x : Joint => (ToneRead.energy r x.1 - ToneRead.energy r x.2 : ℂ)) := by
    ext ⟨i,j⟩ y
    rw [LinearMap.toMatrix'_apply,ToneRead.value,Matrix.diagonal_apply]
    split <;> simp
  rw [h]
  change _ * _ = _ * _
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases b : ρ (i,j) (k,l) = 0
  · simp [b]
  rcases g i j k l b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [mul_comm]

theorem supported (g : Masked ρ) (M : Operator Joint) (i j : Site)
    (h : ∀ k l, k ≠ i → l ≠ j → M (Meter.ket (k,l)) (i,j) = 0) :
    (LinearMap.toMatrix' M * ρ) (i,j) (i,j) = M (Meter.ket (i,j)) (i,j) * ρ (i,j) (i,j) := by
  have e : ∀ y, LinearMap.toMatrix' M (i,j) y = M (Meter.ket y) (i,j) := by
    intro y
    rw [LinearMap.toMatrix'_apply]
    have a : (fun z => if z = y then (1:ℂ) else 0) = Meter.ket y := by
      funext z
      simp [Meter.ket,eq_comm]
    rw [a]
  rw [Matrix.mul_apply,sum_eq_single_of_mem (i,j) (mem_univ _),e]
  rintro ⟨k,l⟩ _ b
  rw [e]
  by_cases a : ρ (k,l) (i,j) = 0
  · simp [a]
  rcases g k l i j a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have c : k ≠ i := fun m => b (by rw [m])
    rw [h k k c c,zero_mul]
  exact (b rfl).elim

end ClockNetwork.SeparableClock
