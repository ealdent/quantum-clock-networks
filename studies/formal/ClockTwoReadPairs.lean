import Formal.ClockTwoReadResult

/-!
Unique sums of distinct pairs allow a diagonal doubleton to have the same sum. Even then the sector contains at most three ordered words.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwoRead
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open SumCapacity (Can)
attribute [-instance] Fintype.decidablePiFintype

variable {S T : Finset (Bool → Site d)} {X Y : Bool → Site d} {z : ℝ}


def Weak (A : Fin d → ℝ) :=
  ∀ i j k l : Fin d, i ≠ j → k ≠ l → A i + A j = A k + A l →
    ({i,j} : Finset (Fin d)) = {k,l}

theorem tied (h : Function.Injective A) (S : Finset (Bool → Site d)) (c : S ⊆ group A r z)
    (a : ∀ X ∈ S, key true X = key false X) : S.card ≤ 1 := by
  rw [card_le_one]
  intro X p Y q
  have l := (pair (c p)).trans (pair (c q)).symm
  rw [← a X p,← a Y q] at l
  exact same (c p) (c q) true h (h (by linarith))

theorem off (h : Function.Injective A) (g : Weak A) (S : Finset (Bool → Site d))
    (c : S ⊆ group A r z) (a : ∀ X ∈ S, key true X ≠ key false X) : S.card ≤ 2 := by
  by_cases t : S.Nonempty
  · obtain ⟨X,p⟩ := t
    apply le_trans _ (card_le_two (a:=key true X) (b:=key false X))
    apply card_le_card_of_injOn (key true) _ (fun _ i _ j => same (c i) (c j) true h)
    intro Y q
    have e := g _ _ _ _ (a X p) (a Y q) ((pair (c p)).trans (pair (c q)).symm)
    change key true Y ∈ _
    rw [e]
    exact mem_insert_self _ _
  simp [not_nonempty_iff_eq_empty.mp t]

theorem at_most_three (h : Function.Injective A) (g : Weak A) (r : ℕ) (z : ℝ) :
    (group A r z).card ≤ 3 := by
  let S := group A r z
  have a := tied h _ (filter_subset (fun X => key true X = key false X) S)
    (fun _ i => (mem_filter.mp i).2)
  have b := off h g _ (filter_subset (fun X => ¬key true X = key false X) S)
    (fun _ i => (mem_filter.mp i).2)
  rw [← filter_card_add_filter_neg_card_eq_card (s:=group A r z) (fun X => key true X = key false X)]
  exact Nat.add_le_add a b

end ClockNetwork.TwoRead
