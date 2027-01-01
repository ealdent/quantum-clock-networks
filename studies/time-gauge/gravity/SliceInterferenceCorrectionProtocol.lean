import SliceInterferenceCorrectionCommute

/-! # Finite outcome branches that preserve the separating observable -/
noncomputable section
namespace ADM.Slice.Interference
open Filter Set MeasureTheory Shift Pair
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {ξ ζ : H} {d r s t σ τ : ℝ}

open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
variable {s₀ c a T ε p : ℝ} {u : Atlas s₀ c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}
variable {A B M : Op H} {f : ℝ → ℝ}

variable (q : Launch u a j p T ε γ)

theorem shear_list (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) (L : List (Op H))
    (hL : ∀ B ∈ L, Commute B (Family.shear q 0)) :
    ⟪ξ,L.prod (U d ξ)⟫_ℂ = 0 ∧ ⟪U d ξ,L.prod ξ⟫_ℂ = 0 :=
  shear_orthogonal q hd hT hξ (list_commute L hL)

theorem shear_list_mean (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) (hσ : σ^2 = 1) (L : List (Op H))
    (hL : ∀ B ∈ L, Commute B (Family.shear q 0)) (hA : Commute A (Family.shear q 0)) :
    ⟪L.prod (state d ξ σ), A (L.prod (state d ξ σ))⟫_ℂ =
      (⟪L.prod ξ,A (L.prod ξ)⟫_ℂ + ⟪L.prod (U d ξ),A (L.prod (U d ξ))⟫_ℂ)/2 :=
  (shear_blind q hd hT hξ).branch (Family.shear_self q 0) (list_commute L hL) hA hσ

theorem shear_protocol (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) (hB : Protocol (Family.shear q) 0 t B) :
    Blind (Family.shear q t) (B ξ) (B (U d ξ)) :=
  (shear_blind q hd hT hξ).transport (Family.shear_self q 0) (Family.shear_self q t)
    (hB.intertwines (shift_intertwines _ _ _))

theorem shear_protocol_mean (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) (hσ : σ^2 = 1)
    (hB : Protocol (Family.shear q) 0 t B) (hA : Commute A (Family.shear q t)) :
    ⟪B (state d ξ σ), A (B (state d ξ σ))⟫_ℂ =
      (⟪B ξ,A (B ξ)⟫_ℂ + ⟪B (U d ξ),A (B (U d ξ))⟫_ℂ)/2 := by
  rw [state,map_join]
  exact (shear_protocol q hd hT hξ hB).mean hσ hA

theorem shear_protocol_weight (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) (hσ : σ^2 = 1)
    (hB : Protocol (Family.shear q) 0 t B) :
    ‖B (state d ξ σ)‖^2 = (‖B ξ‖^2 + ‖B (U d ξ)‖^2)/2 := by
  rw [state,map_join]
  exact (shear_protocol q hd hT hξ hB).weight hσ

theorem fringe_not_commute (hd : 0 < d) (hT : d/2+d ≤ T/8)
    (hξ : Supported (Icc 0 (d/2)) ξ) (hn : ‖ξ‖ = 1) :
    ¬ Commute (fringe d) (Family.shear q 0) := by
  intro h
  have he := congrArg Complex.re (shear_equal q hd hT hξ h)
  obtain ⟨hp,hm,_⟩ := fringe_split hd hξ hn
  rw [hp,hm] at he
  norm_num at he

#print axioms shear_list
#print axioms shear_list_mean
#print axioms shear_protocol
#print axioms shear_protocol_mean
#print axioms shear_protocol_weight
#print axioms fringe_not_commute

end ADM.Slice.Interference
