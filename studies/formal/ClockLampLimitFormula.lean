import Formal.ClockLampLimitTriangle

/-!
Five coefficients suffice. The two largest and the squared
length of the other three determine the discrimination limit.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum HiddenBit Arithmetic
open scoped ComplexConjugate

abbrev x₀ := mass 0
abbrev y₀ := mass 1
def z₀ := 1-x₀-y₀
def tailSq := (mass 2)^2 + (mass 3)^2 + (mass 4)^2
def ceiling := Real.sqrt (square x₀ y₀ z₀ tailSq)

structure Setting (α β : ℂ) : Prop where
  first : Complex.normSq α = 1
  second : Complex.normSq β = 1
  close : 1 + (α-1)*(x₀:ℂ) + (β-1)*(y₀:ℂ) = 0

theorem setting : ∃ α β, Setting α β := by
  obtain ⟨α,β,f,g,h⟩ := HiddenBit.phases
  exact ⟨α,β,f,g,h⟩

theorem explicit (α β : ℂ) : amplitudes α β =
    ![α * x₀,β * y₀,(mass 2:ℂ),(mass 3:ℂ),(mass 4:ℂ)] := by
  funext i
  fin_cases i <;> simp [amplitudes,Density.mask,idx2,Compressed.row2,x₀,y₀]

theorem magnitude {α β : ℂ} (f : Complex.normSq α = 1) (g : Complex.normSq β = 1) :
    weight (amplitudes α β) = x₀^2+y₀^2+tailSq := by
  rw [explicit]
  simp [weight,tailSq,Fin.sum_univ_succ,Complex.normSq_mul,f,g,Complex.normSq_ofReal]
  ring

theorem vector (α β : ℂ) :
    conj (overlapSum (amplitudes 1 1) (amplitudes α β)) =
      (x₀:ℂ)*(α*x₀) + (y₀:ℂ)*(β*y₀) + tailSq := by
  rw [explicit,explicit]
  simp [overlapSum,tailSq,Fin.sum_univ_succ]
  ring

end ClockNetwork.LampLimit
