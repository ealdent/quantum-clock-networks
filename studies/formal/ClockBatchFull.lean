import Formal.ClockBatchLower

/-!
For global stability the conclusion needs no phase
uncertainty at all. At a known diagonal phase and known
origin the two signs have identical zero-probability
events, for any finite number of preparations.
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

theorem even_known (h : State ρ) (g : Stable F ρ univ)
    (a : Effect M) (p : UnitPhases d) (s₀ : I → ℝ) (f e : Bool)
    (b : chance M F ρ s₀ d f = 0) : chance M F ρ s₀ d e = 0 := by
  have r := (zero h (unit F s₀ f p) a).mp b
  apply (zero h (unit F s₀ e p) a).mpr
  intro v
  obtain ⟨w,u⟩ := replace g s₀ v f e
  have k (z : (I → Z) → ℂ) : cut univ z = z := by funext x;simp [cut]
  have q := u d
  rw [k,k] at q
  rw [← q,r]

theorem full_rank (h : State ρ) (g : Function.Surjective (op ρ)) (a : Effect M)
    (p : UnitPhases d) (s₀ : I → ℝ) (F : Z → ℝ) (f e : Bool) :
    chance M F ρ s₀ d f = 0 ↔ chance M F ρ s₀ d e = 0 :=
  ⟨even_known h (invertible g F) a p s₀ f e,even_known h (invertible g F) a p s₀ e f⟩

theorem by_energy (g : ExchangeRead.Stationary F ρ) :
    Stable F ρ univ := by
  intro a u
  refine ⟨fun i => a (F i) * u i,fun i _ => ?_⟩
  dsimp only
  rw [BinarySign.apply,BinarySign.apply,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases b : ρ i j = 0
  · rw [b,zero_mul,zero_mul,mul_zero]
  rw [g _ _ b,mul_left_comm]

end ClockNetwork.Batch
