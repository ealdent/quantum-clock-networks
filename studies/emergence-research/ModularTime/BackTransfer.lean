import ModularTime.BackAnchors

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

variable {X : Type*}

def coord {n : ℕ} (x : X → H) (q : Fin n → X) (i : X) (j : Fin n) : ℝ :=
  ‖⟪x i,x (q j)⟫_ℂ‖^2

/-- A realization of the rival outer vectors in terms of finitely many observed scalars.
The rival space can be infinite dimensional and need not be complete. -/
theorem realization [FiniteDimensional ℂ H] (x : X → H) (y : X → K) (g : K)
    (h : ∀ i j, ‖⟪x i,x j⟫_ℂ‖^2 = ‖⟪y i,y j⟫_ℂ‖^2) :
    ∃ (n : ℕ) (q : Fin n → X) (L : (Fin n → ℝ) →L[ℝ] K),
      ∀ i, L (coord x q i) = outer (y i) g := by
  obtain ⟨n,q,hq⟩ := anchors x
  suffices ∃ L : (Fin n → ℝ) →ₗ[ℝ] K, ∀ i, L (coord x q i) = outer (y i) g by
    obtain ⟨L,hL⟩ := this
    exact ⟨n,q,LinearMap.toContinuousLinearMap L,hL⟩
  apply extend_relation (coord x q) (fun i => outer (y i) g)
  intro s a ha
  have he := hq s a (fun i => by
    simpa [Finset.sum_apply,coord] using congrFun ha i)
  apply vanish (fun i : s => y i) a g
  apply Finset.sum_eq_zero
  intro i _
  apply mul_eq_zero_of_right
  simpa only [h, norm_inner_symm (𝕜:=ℂ) (y i)] using he i

end ModularTime.ReturnTest

