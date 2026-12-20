import Formal.ClockCycleSpreadPrefix

/-!
Every positive matrix has a profile indexed by the decreasing eigenvalues from the spectral theorem. Conjugating a profile makes the same list available in a different basis.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleSpread
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z : Type} [Fintype Z] {A B C D X Y : Mat Z}
variable {i j k l : ℕ} {d n : ℕ}
variable {α β γ : ℕ → ℝ} {P Q R : ℕ → Mat Z}
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
variable {U : Mat Z} {e : Z ≃ Fin d}

def sorted (h : A.PosSemidef) (j : ℕ) :=
  if g : j < Fintype.card Z then h.isHermitian.eigenvalues₀ ⟨j,g⟩ else 0

def labels (Z : Type) [Fintype Z] : Z ≃ Fin (Fintype.card Z) :=
  (Fintype.equivOfCardEq (Fintype.card_fin _)).symm

theorem sorted_nn (h : A.PosSemidef) (j : ℕ) : 0 ≤ sorted h j := by
  rw [sorted]
  split
  next g =>
    obtain ⟨i,e⟩ := (labels Z).surjective ⟨j,g⟩
    rw [← e]
    exact h.eigenvalues_nonneg i
  exact le_rfl

theorem ordered (h : A.PosSemidef) : ListOf (Fintype.card Z) (sorted h) := by
  refine ⟨by simp [sorted],?_⟩
  intro i j a _
  by_cases b : j < Fintype.card Z
  · rw [sorted,sorted,dif_pos b,dif_pos (a.trans_lt b)]
    exact h.isHermitian.eigenvalues₀_antitone a
  rw [sorted,dif_neg b]
  exact sorted_nn h i

theorem profile (h : A.PosSemidef) : Profile A (sorted h) := by
  refine ⟨_,labels Z,h.isHermitian.eigenvectorUnitary.val,ordered h,
    h.isHermitian.eigenvectorUnitary.property.1,?_⟩
  have e : diagonal (labels Z) (sorted h) =
      Matrix.diagonal (RCLike.ofReal ∘ h.isHermitian.eigenvalues) := by
    unfold diagonal
    congr 1
    funext i
    rw [sorted,dif_pos (labels Z i).isLt]
    rfl
  rw [e]
  exact h.isHermitian.spectral_theorem

theorem rotated (p : Profile A α) (q : BasisChange U) : Profile (changeBasis U A) α := by
  obtain ⟨d,e,V,a,b,rfl⟩ := p
  exact ⟨d,e,U*V,a,UnitaryAverage.compose q b,
    by simp only [changeBasis,Matrix.conjTranspose_mul,mul_assoc]⟩

theorem cardinal (e : Z ≃ Fin d) : Fintype.card Z = d :=
  (Fintype.card_congr e).trans (Fintype.card_fin _)

end ClockNetwork.CycleSpread
