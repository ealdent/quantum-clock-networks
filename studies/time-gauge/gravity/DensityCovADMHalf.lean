import DensityCovADM
import DensityCovADMMomentum

/-! # Every coordinate momentum in the nonzero ADM half-weight branch -/
noncomputable section
namespace ADM.Quantum.DensityCov
open TorusSpace Wheeler ADM.Quantum.Half
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 205000
set_option maxHeartbeats 1000000

variable (u : Interaction) (Λ : ℝ) {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {J : Wave →ₗ[ℂ] E} {W : Submodule ℂ Wave} {p : Wave}

def halfMode (p : Wave) (k : Momentum.Label) : Wave :=
  halfH u Λ (Momentum.cosine k) p - Complex.I • halfH u Λ (Momentum.sine k) p

theorem halfMode_mem (hm : ∀ f, halfH u Λ f p ∈ W) (k : Momentum.Label) :
    halfMode u Λ p k ∈ W :=
  Momentum.mode_mem (A := weighted u Λ factor_density) (p := p) hm k

/-- Simultaneous eigenvectors already in the original wave space. -/
theorem halfMode_eigen (hp : ∀ X, D X p = 0) (k : Momentum.Label) (i : Fin 3) :
    D (Positivity.axisShift i 1) (halfMode u Λ p k) = (k i : ℂ) • halfMode u Λ p k :=
  Momentum.eigen_exact (A := weighted u Λ factor_density) (p := p)
    (fun j => hp (Positivity.axisShift j 1)) k i

theorem halfMode_norm (hp : ∀ X, D X p = 0) (hm : ∀ f, halfH u Λ f p ∈ W)
    (hd : ∀ X, SymmetricOn W J (D X)) (k : Momentum.Label) :
    ‖J (halfMode u Λ p k)‖ = ‖J (halfH u Λ 1 p)‖ :=
  Momentum.mode_norm (weighted_covariant u Λ factor_density hp hm hd) k

theorem halfMode_orthogonal (hp : ∀ X, D X p = 0) (hm : ∀ f, halfH u Λ f p ∈ W)
    (hd : ∀ X, SymmetricOn W J (D X)) {k l : Momentum.Label} (hkl : k ≠ l) :
    ⟪J (halfMode u Λ p k),J (halfMode u Λ p l)⟫_ℂ = 0 := by
  apply Momentum.orthogonal (A := weighted u Λ factor_density) (p := p) _ hm _ hkl
  · intro i h f
    change J (halfH u Λ f (D (Positivity.axisShift i h) p)) = 0
    rw [hp,map_zero,map_zero]
  · exact fun i => hd (Positivity.axisShift i 1)

theorem halfMode_independent (hp : ∀ X, D X p = 0) (hm : ∀ f, halfH u Λ f p ∈ W)
    (hd : ∀ X, SymmetricOn W J (D X)) (h1 : J (halfH u Λ 1 p) ≠ 0) :
    LinearIndependent ℂ (fun k => J (halfMode u Λ p k)) := by
  apply linearIndependent_of_ne_zero_of_inner_eq_zero
  · intro k
    rw [← norm_ne_zero_iff,halfMode_norm u Λ hp hm hd]
    exact norm_ne_zero_iff.mpr h1
  · exact fun _ _ h => halfMode_orthogonal u Λ hp hm hd h

theorem half_finite [FiniteDimensional ℂ E] (hp : ∀ X, D X p = 0)
    (hm : ∀ f, halfH u Λ f p ∈ W) (hd : ∀ X, SymmetricOn W J (D X)) (f : R) :
    J (halfH u Λ f p) = 0 := by
  apply unit_detects u Λ factor_density hp hm hd _ f
  by_contra he
  exact (Module.Finite.not_linearIndependent_of_infinite _)
    (halfMode_independent u Λ hp hm hd he)

/-- The coordinate translation generators have no finite norm bound on W. -/
theorem half_unbounded (hp : ∀ X, D X p = 0) (hm : ∀ f, halfH u Λ f p ∈ W)
    (hd : ∀ X, SymmetricOn W J (D X)) (h1 : J (halfH u Λ 1 p) ≠ 0)
    (i : Fin 3) (C : ℝ) :
    ∃ v ∈ W, C * ‖J v‖ < ‖J (D (Positivity.axisShift i 1) v)‖ := by
  apply Momentum.unbounded (A := weighted u Λ factor_density) (p := p) _ _ hm h1 i C
  · intro j h f
    change J (halfH u Λ f (D (Positivity.axisShift j h) p)) = 0
    rw [hp,map_zero,map_zero]
  · exact fun j h f g => hd (Positivity.axisShift j h) (hm f) (hm g)

#print axioms halfMode_eigen
#print axioms halfMode_norm
#print axioms halfMode_orthogonal
#print axioms halfMode_independent
#print axioms half_finite
#print axioms half_unbounded
end ADM.Quantum.DensityCov
