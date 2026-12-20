import Formal.ClockBatchFull

/-!
A vector belongs to the range of a Hermitian matrix iff
it is orthogonal to its kernel. This converts a test
of the full support into a test of the missing directions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Batch
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

theorem inverse (h : ρ.IsHermitian) (b : ∀ u, op ρ u = 0 → dot u v = 0) :
    ∃ w, op ρ w = v := by
  let B := Reservoir.energyBasis (BinarySign.symmetric h)
  let z := fun i => Reservoir.component B v i / (B.energy i:ℂ)
  refine ⟨Reservoir.synth B z,?_⟩
  apply Grouped.coeff_eq B
  intro i
  rw [Reservoir.diagonalize,show Reservoir.component B (Reservoir.synth B z) i = z i from
    B.toFamily.component _ _]
  by_cases e : B.energy i = 0
  · have r := B.eigen i
    rw [Eigen,e,Complex.ofReal_zero,zero_smul] at r
    rw [e,Complex.ofReal_zero,zero_mul]
    exact (b _ r).symm
  unfold z
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr e)

theorem orthogonal (h : ρ.IsHermitian) :
    Reach ρ univ v ↔ ∀ u, op ρ u = 0 → dot u v = 0 := by
  constructor
  · rintro ⟨w,b⟩ u g
    have r : op ρ w = v := funext fun i => b i (mem_univ _)
    rw [← r,BinarySign.symmetric h,g]
    simp [dot]
  intro k
  obtain ⟨w,r⟩ := inverse h k
  exact ⟨w,fun _ _ => congrFun r _⟩

theorem move (F : Z → ℝ) (u v : Z → ℂ) (a : ℝ → ℂ) :
    dot u (fun i => a (F i) * v i) = dot (fun i => conj (a (F i)) * u i) v := by
  rw [dot,dot]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,starRingEnd_self_apply];ring

theorem kernel (h : ρ.IsHermitian) :
    Stable F ρ univ ↔ ∀ a : ℝ → ℂ, ∀ u, op ρ u = 0 →
      op ρ (fun i => a (F i) * u i) = 0 := by
  constructor
  · intro g a u b
    let v := fun i => a (F i) * u i
    apply zero_of_weight
    have r := (orthogonal h).mp (g (fun t => conj (a t)) (op ρ v)) u b
    rw [move F u (op ρ (op ρ v)) (fun t => conj (a t))] at r
    simp only [starRingEnd_self_apply] at r
    change dot v (op ρ (op ρ v)) = 0 at r
    rw [BinarySign.symmetric h,dot_self,Complex.ofReal_eq_zero] at r
    exact r
  intro g a u
  apply (orthogonal h).mpr
  intro v b
  rw [move,BinarySign.symmetric h,g (fun t => conj (a t)) v b]
  simp [dot]

end ClockNetwork.Batch
