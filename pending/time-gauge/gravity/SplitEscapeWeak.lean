import SplitEscapeCompact
import SplitEscapeRecursion
import SplitBessel

/-! # No bounded approximate eigenvector can have a fixed nonzero weak component -/
noncomputable section
namespace ADM.Split.Escape
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitWick.Grid SplitWick.Recovery
open scoped InnerProductSpace ComplexConjugate
variable {β κ : Type} {B : ℕ → Op β κ} {V : ℝ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Poly β κ → H} {x y : ℕ → H} {z : ℕ → ℂ} {a Z : ℂ}

theorem test_bounds (hJ : Realizes J) (h : GaussianMoments B V) (hs : Energy.Symmetric B)
    (hg : Graph J B x y) (hx : ∃ C : ℝ, ∀ᶠ j in atTop, ‖x j‖ ≤ C)
    (hr : Tendsto (fun j => y j - z j • x j) atTop (𝓝 0))
    (u : Poly β κ) :
    (∃ C : ℝ, ∀ᶠ j in atTop, ‖⟪J u,x j⟫_ℂ‖ ≤ C) ∧
      ∃ D : ℝ, ∀ᶠ j in atTop, ‖z j * ⟪J u,x j⟫_ℂ‖ ≤ D := by
  obtain ⟨C,hC⟩ := hx
  obtain ⟨D,hD⟩ := bounded_rung hJ h hs u 1
  obtain ⟨M,hM⟩ := hr.norm.isBoundedUnder_le.eventually_le
  refine ⟨⟨‖J u‖ * C,?_⟩,⟨D*C + ‖J u‖*M,?_⟩⟩
  · filter_upwards [hC] with j hj
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hj (norm_nonneg _))
  filter_upwards [hC,hD,hM] with j hj hd hm
  have e : z j * ⟪J u,x j⟫_ℂ =
      ⟪J (B j u),x j⟫_ℂ - ⟪J u,y j - z j • x j⟫_ℂ := by
    rw [inner_sub_right,inner_smul_right,hg j,sub_sub_cancel]
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans ?_)
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hm (norm_nonneg _))))
  exact mul_le_mul hd hj (norm_nonneg _) ((norm_nonneg _).trans hd)

theorem basic_escape (hJ : Realizes J) (h : GaussianMoments B V)
    (hs : Energy.Symmetric B) (hp : 0 < V) (hg : Graph J B x y)
    (hx : ∃ C : ℝ, ∀ᶠ j in atTop, ‖x j‖ ≤ C)
    (hr : Tendsto (fun j => y j - z j • x j) atTop (𝓝 0)) (u : Poly β κ) :
    Tendsto (fun j => ⟪J u,x j⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨hc,hd⟩ := test_bounds hJ h hs hg hx hr u
  refine compact _ z hc hd (fun p hpt a b ha hb => ?_)
  have h' : GaussianMoments (B ∘ p) V := fun k w v => (h k w v).comp hpt
  have hs' : Energy.Symmetric (B ∘ p) := fun i => hs (p i)
  have hg' : Graph J (B ∘ p) (x ∘ p) (y ∘ p) := fun i => hg (p i)
  have hx' : ∃ C : ℝ, ∀ᶠ j in atTop, ‖(x ∘ p) j‖ ≤ C := by
    obtain ⟨C,hC⟩ := hx
    exact ⟨C,hpt.eventually hC⟩
  exact Hermite.bessel_zero hp (sq_nonneg _) hx' (pairings hJ h' hs' u)
    (graph_rung hJ h' hs' hg' (hr.comp hpt) hb u ha)

#print axioms test_bounds
#print axioms basic_escape

end ADM.Split.Escape
