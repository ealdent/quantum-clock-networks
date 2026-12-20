import Formal.ClockPhaseDriftInterpolate

/-!
Equality of summed drift frequencies need only fix the
phase product on populated rows. Labels outside support can
carry arbitrary degeneracies. In particular this permits
a drift on the left clock alone for matched clock pairs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseDrift
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}


def Live (ρ : Mat Z) (x : I → Z) := ∀ k, ∃ j, ρ (x k) j ≠ 0

def Resolves (G : Z → ℝ) (ρ : Mat Z) :=
  ∀ {I : Type} [Fintype I] {x y : I → Z}, Live ρ x → Live ρ y →
    frequency G x = frequency G y → ∀ d, tag d x = tag d y

theorem full (h : LinearIndependent ℚ G) (ρ : Mat Z) : Resolves G ρ :=
  fun _ _ e d => symmetric h e d

omit [Fintype Z] in
theorem shifted (h : Resolves G ρ) (c : ℝ) :
    Resolves (fun i => G i + c) ρ := by
  intro I _ x y u v e
  rw [translate,translate,add_right_cancel_iff] at e
  exact h u v e

omit [Fintype Z] in
theorem lift {A : J → ℝ} (b : LinearIndependent ℚ A)
    (l : Z → J) (r : J → Z) (a : ∀ i j, ρ i j ≠ 0 → r (l i) = i) :
    Resolves (fun i => A (l i)) ρ := by
  intro I _ x y u v e d
  have p (x : I → Z) (g : Live ρ x) : tag (fun j => d (r j)) (l ∘ x) = tag d x := by
    apply prod_congr rfl
    intro k _
    obtain ⟨j,w⟩ := g k
    simp [a _ j w]
  rw [← p x u,← p y v]
  exact symmetric b e _

theorem populated {x : I → Z} {u : I → Z → ℂ}
    (e : emit p (Batch.columns ρ u) x ≠ 0) : Live ρ x := by
  intro k
  by_contra! b
  apply e
  have g : Batch.columns ρ u k (x k) = 0 := by simp [Batch.columns,BinarySign.apply,b]
  rw [emit,Batch.tensor,prod_eq_zero (mem_univ k) g,mul_zero]

end ClockNetwork.PhaseDrift
