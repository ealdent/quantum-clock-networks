import SplitEscapeOrtho

/-! # Testing the adjoint graph against cutoff-dependent polynomials -/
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

theorem test_sub (hJ : Realizes J) (u v : Poly β κ) (w : H) :
    ⟪J (u - v),w⟫_ℂ = ⟪J u,w⟫_ℂ - ⟪J v,w⟫_ℂ := by
  refine hJ.dense.induction_on (p:=fun t => ⟪J (u - v),t⟫_ℂ = ⟪J u,t⟫_ℂ - ⟪J v,t⟫_ℂ) w
    (isClosed_eq (continuous_const.inner continuous_id)
      ((continuous_const.inner continuous_id).sub (continuous_const.inner continuous_id))) ?_
  intro q
  rw [hJ.inner,hJ.inner,hJ.inner,left_sub]

theorem pairings (hJ : Realizes J) (h : GaussianMoments B V)
    (hs : Energy.Symmetric B) (u : Poly β κ) (k l : ℕ) :
    Tendsto (fun j => ⟪J (rung (B j) V u k),J (rung (B j) V u l)⟫_ℂ) atTop
      (𝓝 (if k=l then ((Hermite.weight V k * ‖J u‖^2 : ℝ):ℂ) else 0)) := by
  have hv : gram u u = ((‖J u‖^2:ℝ):ℂ) := by
    rw [←hJ.inner,inner_self_eq_norm_sq_to_K]
    simp
  simp only [hJ.inner,Complex.ofReal_mul]
  simpa only [hv] using ortho h hs u k l

theorem bounded_rung (hJ : Realizes J) (h : GaussianMoments B V)
    (hs : Energy.Symmetric B) (u : Poly β κ) (k : ℕ) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ‖J (rung (B j) V u k)‖ ≤ C := by
  have ht := (Real.continuous_sqrt.tendsto _).comp ((Complex.continuous_re.tendsto _).comp (pairings hJ h hs u k k))
  have eq (x : H) : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  simp only [Function.comp_def,eq,Real.sqrt_sq (norm_nonneg _)] at ht
  exact ht.isBoundedUnder_le.eventually_le

#print axioms test_sub
#print axioms pairings
#print axioms bounded_rung

end ADM.Split.Escape
