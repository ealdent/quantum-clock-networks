import SplitEscapeWeak
import SplitTotal

/-! # Weak escape of any bounded approximate eigensequence of the gravitational normal -/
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

theorem weak_zero (hJ : Realizes J) (h : GaussianMoments B V)
    (hs : Energy.Symmetric B) (hp : 0 < V) (hg : Graph J B x y)
    (hx : ∃ C : ℝ, ∀ᶠ j in atTop, ‖x j‖ ≤ C)
    (hr : Tendsto (fun j => y j - z j • x j) atTop (𝓝 0)) (w : H) :
    Tendsto (fun j => ⟪x j,w⟫_ℂ) atTop (𝓝 0) := by
  rw [←inner_zero_left (𝕜:=ℂ) w]
  refine moving hJ.dense hx ?_ tendsto_const_nhds
  intro u
  rw [inner_zero_left]
  simpa only [Function.comp_def,inner_conj_symm,map_zero] using
    (Complex.continuous_conj.tendsto _).comp (basic_escape hJ h hs hp hg hx hr u)

open SplitADM Moment

theorem normal_escape {J : CellPoly → H} {f : R} (hf : f ≠ 0) (hJ : Realizes J)
    (hg : Graph J (W.action (normal f)) x y)
    (hx : ∃ C : ℝ, ∀ᶠ j in atTop, ‖x j‖ ≤ C)
    (hr : Tendsto (normalize speed (fun j => y j - z j • x j)) atTop (𝓝 0))
    (w : H) : Tendsto (fun j => ⟪x j,w⟫_ℂ) atTop (𝓝 0) := by
  refine weak_zero (z:=fun j => (speed j:ℂ)⁻¹ * z j) hJ (normal_limit f)
    (symmetric_rescale (W.symmetric _) _) (variance_pos hf) (hg.rescaled hJ speed) hx ?_ w
  unfold Recovery.normalize at hr
  simpa only [Recovery.normalize,smul_sub,smul_smul] using hr

theorem bounded_forcing {J : CellPoly → H} {f : R} (hf : f ≠ 0) (hJ : Realizes J)
    (hg : Graph J (W.action (normal f)) x y)
    (hx : ∃ C : ℝ, ∀ᶠ j in atTop, ‖x j‖ ≤ C)
    (hr : ∃ M : ℝ, ∀ᶠ j in atTop, ‖y j - z j • x j‖ ≤ M)
    (w : H) : Tendsto (fun j => ⟪x j,w⟫_ℂ) atTop (𝓝 0) :=
  normal_escape (z:=z) hf hJ hg hx (bounded_normalize speed_top hr) w

#print axioms weak_zero
#print axioms normal_escape
#print axioms bounded_forcing

end ADM.Split.Escape
