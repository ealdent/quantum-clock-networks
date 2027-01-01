import SplitArealChange

/-! # The axial constraint data yield a timelike vacuum area clock -/
noncomputable section
namespace ADM.Split.Areal
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped ContDiff
open SplitADM Repeat
open AxialData (Longitudinal)
open Gowdy (Field)
variable {p t : ℝ} {a : R}

open Gowdy (halfPlane)
variable {φ γ ψ η : Field}

theorem constraints (hp : p ≠ 0) (ha : Longitudinal a) (t : ℝ) :
    (∀ n, AxialData.OnGrid (restrict n (seed p a t))) ∧
    (∀ f, Torus.flat.H (state (seed p a t)) (minimal 0) Torus.cell f = 0) ∧
    (∀ X, Torus.flat.D (state (seed p a t)) Torus.cell X = 0) := by
  have hz : Longitudinal 0 := fun _ _ _ => by simp only [map_zero]
  exact ⟨AxialData.all_grids hp ha hz t, AxialData.full_vacuum hp ha hz t⟩

/-- A geometric clock and a change of a second geometric quantity at nearby readings. -/
theorem polarized (hp : p ≠ 0) (ht : t ≠ 0) (ha : Longitudinal a)
    (hv : ∃ x y, eval x a ≠ eval y a) :
    ∃ φ γ, Evolved p t a φ γ ∧
      (∀ i j, Gowdy.Periodic (space p t φ γ i j)) ∧
      (∀ i j, ContDiffOn ℝ ∞ (space p t φ γ i j) halfPlane ∧
        ContDiffOn ℝ ∞ (dual p t φ γ i j) halfPlane) ∧
      (∀ z ∈ halfPlane, ∀ i j, Gowdy.ricci (connection p t φ γ) i j z = 0) ∧
      (∀ T : ℝ, 0 < T → ∃ x : ℝ,
        Gowdy.riemann (connection p t φ γ) 2 3 2 3 (T,x) ≠ 0 ∨
        Gowdy.riemann (connection p t φ γ) 3 1 3 1 (T,x) ≠ 0) ∧
      (∀ x i j, along p t φ γ x i j 0 = eval x (metric (seed p a t) i j) ∧
        recover (fun k l => deriv (along p t φ γ x k l) 0) i j =
          eval x (momentum (seed p a t) i j)) ∧
      (∀ z ∈ halfPlane, Gowdy.gradientNorm (dual p t φ γ) (area p t φ γ) z < 0) ∧
      (∀ x r : ℝ, 0 < r →
        ∃! τ : ℝ, 0 < epoch p t τ ∧ area p t φ γ (epoch p t τ,x) = r) ∧
      (∀ x, lengthSq p t φ x 1 = 1) ∧
      (∀ᶠ r in 𝓝[≠] (1:ℝ), 0 < r ∧ ∀ b : ℝ → ℝ, Function.Surjective b →
        Varies (fun x => lengthSq p t φ (b x) r)) := by
  obtain ⟨φ,γ,h⟩ := develop hp ht a
  exact ⟨φ,γ,h,Gowdy.AxialScale.toroidal _ h.torus,smooth_metric hp ht h,vacuum hp ht h,
    curved hp ht ha hv h,
    fun x i j => ⟨initial_metric hp ht h x i j,initial_momentum hp ht ha h x i j⟩,
    timelike hp ht φ γ,fun x _ hr => unique_reading hp ht φ γ x hr,emerges hp ht ha hv h⟩

#print axioms constraints
#print axioms polarized

end ADM.Split.Areal
