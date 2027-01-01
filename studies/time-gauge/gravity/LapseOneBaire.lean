import LapseOneFloor
import JetWardLimitBaire
import JetWardLimitSpatial

/-! # A uniform smooth test estimate from lower semicontinuity -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
set_option maxRecDepth 3500

open TorusSpace
open Quantum.JetWard.Regulated (Jets jet jet_step jet_smul)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
def Lower (T : R →ₗ[ℝ] E) :=
  ∀ p : R, ∀ C : ℝ, C < ‖T p‖ → ∃ δ : ℝ, 0 < δ ∧
    ∀ g, Jets 0 δ (g-p) → C < ‖T g‖

def Bounded (T : R →ₗ[ℝ] E) (m : ℕ) :=
  ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ p : R, Jets m δ p → ‖T p‖ ≤ B

open Quantum.JetWard.Regulated (Net Caps)

/-- A norm that is lower semicontinuous in the uniform topology costs
at most finitely many derivatives on the smooth test space. -/
theorem Lower.bounded {T : R →ₗ[ℝ] E} (h : Lower T) : ∃ m, Bounded T m := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let U : Net Unit (fun _ => E) := fun _ => MultilinearMap.ofSubsingleton ℝ R E () T
  have hc : Caps U := fun f => ⟨‖T (f ())‖,norm_nonneg _,fun _ => le_rfl⟩
  have hl : Quantum.JetWard.Regulated.Lower U := by
    intro n f i u C hC
    cases i
    change C < ‖T (Function.update f () u ())‖ at hC
    rw [Function.update_self] at hC
    obtain ⟨δ,hδ,hg⟩ := h u C hC
    refine ⟨0,δ,hδ,fun g he => ?_⟩
    change C < ‖T (Function.update f () g ())‖
    rw [Function.update_self]
    exact hg g he
  obtain ⟨m,δ,B,hδ,hb,hp⟩ := hl.equibounded hc
  exact ⟨m,δ,B,hδ,hb,fun p h => hp (fun _ => p) (fun _ => h) 0⟩
#print axioms Lower.bounded

end ADM.LapseShell.One
