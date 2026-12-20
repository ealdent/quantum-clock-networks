import Formal.ClockCyclicReadRange

/-!
Range equality transfers the exact zero-error preparation budget. The decision value depends on probabilities, while the conclusive budget can depend only on support.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CyclicRead
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I]
variable {ρ σ : Mat Z} {F H : Z → ℝ} {m n d r : ℕ} {s t : ℝ} {i j : Z}
open BinarySign (mat op)
open ExchangeRead (shifted angle)
variable {A B : Mat Z} {T : Operator Z} {k l : Fin m}
open BandClock (Site band node atom localClock)
variable {P δ : ℝ} {x y : Site d} {w : Fin r → ℝ}
variable {u : Fin r → ℝ} {z : I → Site d → ℂ}
variable {R : Operator (Site d)} {B : I → Operator (Site d)}


theorem stable {S : Finset Z} (e : LinearMap.range (op ρ) = LinearMap.range (op σ))
    (g : Batch.Stable F ρ S) : Batch.Stable F σ S := by
  intro z v
  have q : op σ v ∈ LinearMap.range (op ρ) := e.symm ▸ LinearMap.mem_range_self _ _
  obtain ⟨u,b⟩ := q
  obtain ⟨t,h⟩ := g z u
  have y : op ρ t ∈ LinearMap.range (op σ) := e ▸ LinearMap.mem_range_self _ _
  obtain ⟨x,k⟩ := y
  refine ⟨x,fun i a => ?_⟩
  rw [k,h _ a,b]

theorem enough (F : Z → ℝ) (e : LinearMap.range (op ρ) = LinearMap.range (op σ)) (n : ℕ) :
    Batch.Enough F ρ n ↔ Batch.Enough F σ n := by
  exact ⟨fun ⟨S,g,k⟩ => ⟨S,g,fun p => k (stable e.symm p)⟩,
    fun ⟨S,g,k⟩ => ⟨S,g,fun p => k (stable e p)⟩⟩

theorem cost (p : 0 < r) (h : r < d) (g : Law w) (a : ∀ i, 0 < w i) (n : ℕ) :
    OrbitRead.Achievable (BandClock.total d) (localClock d) (source d w) n ↔ r+1 ≤ n := by
  rw [OrbitRead.classification (state (p.trans h) h.le g) (stationary d w),
    enough _ (span h.le a)]
  exact BandClock.threshold (BandClock.local_inj d) p h n

end ClockNetwork.CyclicRead
