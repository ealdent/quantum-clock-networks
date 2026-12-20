import Formal.ClockTickLimitIdle

/-!
Build the sharp POVM, check its Born probabilities entry by entry and preserve any common diagonal conservation law.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TickLimit
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open BinarySign (mat op)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {ρ σ : Mat Z} {U : I → Mat Z}
variable {A B : Mat Z} {H F : Z → ℝ} {s t : ℝ} {m d r : ℕ} {i j : I} {x y : Z}
variable {T : Operator Z} {M : I → Operator Z}


def reader (U : I → Mat Z) (o i : I) := op (completed U o i)

theorem sharp_reader (h : Readings ρ U) (g : Apart U) (b : sumState U = pinned (sumState U))
    (o i : I) : Storage.Sharp (reader U o i) := by
  obtain ⟨z,e⟩ := sharp h g b o i
  exact ⟨BinarySign.symmetric z,fun v => by rw [reader,op,← Matrix.toLin'_mul_apply,e]⟩

theorem reads (h : Readings ρ U) (g : Apart U) (b : sumState U = pinned (sumState U))
    (o : I) : Reads (reader U o) U := by
  refine ⟨⟨fun i => Storage.yes_effect (sharp_reader h g b o i),?_⟩,?_⟩
  · rw [show reader U o = fun i => Matrix.toLin' (completed U o i) by rfl,
      ← map_sum,complete,Matrix.toLin'_one]
    rfl
  intro i j
  have f : (if o = i then idle U else 0) * U j = 0 := by
    split
    · exact silent h g b j
    rw [zero_mul]
  rw [probability,reader,op,LinearMap.toMatrix'_toLin',completed,add_mul,f,add_zero]
  split
  · next e => rw [e,fixes h g b,(h.state j).normalized,Complex.one_re]
  next e => rw [misses g e,Matrix.trace_zero,Complex.zero_re]

theorem conserves (c : ∀ i, ExchangeRead.Stationary H (U i)) (o i : I) :
    Commute (Epoch.law H) (mat (reader U o i)) := by
  have k (j : I) : Commute (Epoch.law H) (block U j) := by
    apply Epoch.diagonal_law
    intro x y e
    rw [block,inverse,Matrix.diagonal_mul] at e
    exact c j _ _ (right_ne_zero_of_mul e)
  have r : Commute (Epoch.law H) (idle U) :=
    (Commute.one_right _).sub_right (Commute.sum_right univ (block U) _ (fun j _ => k j))
  rw [reader,BinarySign.matrix,completed]
  split
  · exact (k i).add_right r
  rw [add_zero]
  exact k i

end ClockNetwork.TickLimit
