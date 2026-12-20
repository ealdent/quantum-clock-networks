import Formal.ClockSliceReadMeasure

/-!
Join the original and phase-weighted columns in a single block matrix. A rank increase witnesses a vector escaping the original range.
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


def joined (ρ : Mat Z) (S : Finset Z) (g : Z → ℂ) : Matrix S (Z ⊕ Z) ℂ :=
  fun i => Sum.elim (ρ i.val) (fun j => g i.val * ρ i.val j)

theorem action (ρ : Mat Z) (S : Finset Z) (g : Z → ℂ) (u : (Z ⊕ Z) → ℂ) :
    (joined ρ S g).mulVecLin u =
      (rows ρ S).mulVecLin (u ∘ Sum.inl) + cut S (g * op ρ (u ∘ Sum.inr)) := by
  funext i
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
    joined,Sum.elim_inl,Sum.elim_inr,rows,Matrix.submatrix_apply,id_eq,Pi.add_apply,
    cut,LinearMap.coe_mk,AddHom.coe_mk,Pi.mul_apply,BinarySign.apply,Function.comp_apply,
    mul_sum,mul_assoc]

theorem block (ρ : Mat Z) (S : Finset Z) (g v w : Z → ℂ) :
    (joined ρ S g).mulVecLin (Sum.elim w v) =
      (rows ρ S).mulVecLin w + cut S (g * op ρ v) := by
  rw [action]
  rfl

theorem subset (ρ : Mat Z) (S : Finset Z) (g : Z → ℂ) :
    LinearMap.range (rows ρ S).mulVecLin ≤ LinearMap.range (joined ρ S g).mulVecLin := by
  rintro _ ⟨w,rfl⟩
  exact ⟨Sum.elim w 0,by rw [block,map_zero,mul_zero,map_zero,add_zero]⟩

theorem in_range :
    cut S v ∈ LinearMap.range (rows ρ S).mulVecLin ↔ Reach ρ S v := by
  constructor
  · rintro ⟨u,b⟩
    exact ⟨u,fun i a => congrFun b ⟨i,a⟩⟩
  rintro ⟨u,b⟩
  exact ⟨u,funext fun i => b i.val i.property⟩

end ClockNetwork.SliceRead
