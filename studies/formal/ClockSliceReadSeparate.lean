import Formal.ClockSliceReadNeed

/-!
A separation functional on one minimal support gives a detector for either sign. Its required coefficients outside that support vanish.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SliceRead
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G W : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}
variable {D E : Z → ℂ} {x y : Z} {z : ℝ}
variable {L : Form Z}


def cut (S : Finset Z) : (Z → ℂ) →ₗ[ℂ] (S → ℂ) where
  toFun v i := v i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def undo (D : Z → ℂ) : (Z → ℂ) →ₗ[ℂ] (Z → ℂ) where
  toFun v i := v i / D i
  map_add' v w := by funext i;simp [add_div]
  map_smul' c v := by funext i;simp [mul_div_assoc]

def Fits (L : Form Z) (S : Finset Z) := ∀ i ∉ S, L (Meter.ket i) = 0

theorem separate (a : ¬Reach ρ S v) :
    ∃ A : Form S, A (cut S v) ≠ 0 ∧ ∀ w, A (cut S (op ρ w)) = 0 := by
  have b : cut S v ∉ LinearMap.range ((cut S).comp (op ρ)) := by
    rintro ⟨u,h⟩
    exact a ⟨u,fun i p => congrFun h ⟨i,p⟩⟩
  obtain ⟨A,r,e⟩ := Submodule.exists_le_ker_of_notMem b
  exact ⟨A,r,fun w => e ⟨w,rfl⟩⟩

theorem build (c : Circuit ρ S) (b : ¬Flat (E / D) S) (p : UnitPhases D) :
    ∃ L : Form Z, Fits L S ∧ (∀ w, L (D * op ρ w) = 0) ∧ ∃ v, L (E * op ρ v) ≠ 0 := by
  obtain ⟨v,a⟩ := obstruction.mpr ⟨S,Subset.refl _,c,b⟩
  obtain ⟨A,r,e⟩ := separate a
  refine ⟨A.comp ((cut S).comp (undo D)),?_,?_,v,?_⟩
  · intro i g
    have u : cut S (undo D (Meter.ket i)) = 0 := by
      funext j
      have m : j.val ≠ i := fun h => g (h ▸ j.property)
      simp [cut,undo,Meter.ket,Ne.symm m]
    rw [LinearMap.comp_apply,LinearMap.comp_apply,u,map_zero]
  · intro w
    have u : undo D (D * op ρ w) = op ρ w := by
      funext i
      simp [undo,mul_div_cancel_left₀ _ (nz p i)]
    rw [LinearMap.comp_apply,LinearMap.comp_apply,u,e]
  have u : undo D (E * op ρ v) = E / D * op ρ v := by
    funext i
    simp [undo,div_mul_eq_mul_div]
  rw [LinearMap.comp_apply,LinearMap.comp_apply,u]
  exact r

end ClockNetwork.SliceRead
