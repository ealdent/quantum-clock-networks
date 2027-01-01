import BargmannCutoff
import ScaleQuantum

/-! # The neutral physical Hilbert space at finite occupation cutoff -/
noncomputable section
namespace ADM.Quantum.Bargmann
open Filter Set
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000



open ScaleQuantum

/-- A family of matrix elements, compatible with the residual charges.
There is no cutoff on occupation degree until the window is formed. -/
structure Model (ι : Type) where
  charge : Multiset ι → (Fin 3 → ℝ)
  empty : charge 0 = 0
  H : ℝ → Multiset ι → Multiset ι → ℂ
  smooth : ∀ μ ν, ContDiff ℝ ∞ (fun r => H r μ ν)
  symmetric : ∀ r μ ν, H r μ ν = conj (H r ν μ)
  sector : ∀ r μ ν, H r μ ν ≠ 0 → charge μ = charge ν
  rate : ℝ
  moving : rate ≠ 0

namespace Model

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Model ι)

def support (n : ℕ) : Finset (Multiset ι) := by
  classical
  exact (cutoff ι n).filter (fun μ => A.charge μ = 0)

@[simp] theorem mem_support (n : ℕ) (μ : Multiset ι) :
    μ ∈ A.support n ↔ μ.card ≤ n ∧ A.charge μ = 0 := by
  classical
  simp [support]

abbrev Basis (n : ℕ) := ↥(A.support n)

def vacuum (n : ℕ) : A.Basis n := ⟨0,by simp [A.empty]⟩

def block (n : ℕ) (r : ℝ) (p q : A.Basis n) := A.H r p.val q.val

theorem window (n : ℕ) : ScaleQuantum.Window (A.block n) univ :=
  ⟨isOpen_univ,convex_univ,
    fun i j => (A.smooth i.val j.val).continuous.continuousOn,
    fun r _ i j => A.symmetric r i.val j.val⟩

abbrev Physical (n : ℕ) := (A.window n).Physical A.rate

def E (n : ℕ) (r : ℝ) : A.Physical n ≃ₗᵢ[ℂ] ScaleQuantum.State (A.Basis n) :=
  (A.window n).eval A.rate (mem_univ r)

def U (n : ℕ) (r s : ℝ) := (A.window n).U A.rate r s

theorem read (n : ℕ) (r : ℝ) (ψ : A.Physical n) : A.E n r ψ = ψ r := rfl

theorem evolve (n : ℕ) (r s : ℝ) (ψ : A.Physical n) :
    A.U n r s (ψ s) = ψ r := by
  change A.U n r s (A.E n s ψ) = A.E n r ψ
  rw [U,(A.window n).U_apply _ (mem_univ s) (mem_univ r),E,
    LinearIsometryEquiv.symm_apply_apply]
  rfl

#print axioms mem_support
#print axioms window
#print axioms evolve
end Model

end ADM.Quantum.Bargmann
