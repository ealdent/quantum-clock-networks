import Formal.ClockChallengeReader

/-!
Randomizing before the input is chosen cannot beat a product
bound on mean dimension and mean loss. The sizes may differ.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n k : ℕ}

theorem mix {w d r : I → ℝ} {c : ℝ} (p : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1)
    (a : ∀ i, 0 ≤ d i) (b : ∀ i, 0 ≤ r i) (u : 0 ≤ c)
    (l : ∀ i, c ≤ d i * (r i)^k) :
    c ≤ (∑ i, w i * d i) * (∑ i, w i * r i)^k := by
  let V : Option (Fin k) → I → ℝ := fun j => match j with
    | none => d
    | some _ => r
  have q (j : Option (Fin k)) (i : I) : 0 ≤ V j i := by
    cases j
    · exact a i
    exact b i
  have m (i : I) (_ : 0 < w i) : c ≤ ∏ j, V j i := by
    rw [Fintype.prod_option]
    simpa [V] using l i
  have t := geometric p h q (a:=fun j => ∑ i, w i * V j i) (fun j => le_rfl)
    (fun _ => u) m
  rw [← Real.rpow_sum_of_nonneg u (fun i _ => p i),h,Real.rpow_one,Fintype.prod_option] at t
  simpa [V] using t

structure Plan (H : Operator X) (I : Type) [Fintype I] where
  chance : I → ℝ
  nonneg : ∀ i, 0 ≤ chance i
  total : ∑ i, chance i = 1
  space : I → Type
  finite : ∀ i, Fintype (space i)
  reader : ∀ i, @Reader X _ H (space i) (finite i)

end ClockNetwork.Challenge
