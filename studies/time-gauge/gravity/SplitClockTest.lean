import SplitClockBand
import SplitTrace

/-! # Bounded trace and weak stationarity force all fixed slice norms to vanish -/
noncomputable section
namespace ADM.Split.Clock
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitWick.Grid SplitWick.Recovery
open scoped InnerProductSpace ComplexConjugate
variable {β κ : Type} {B : ℕ → Op β κ} {V : ℝ}
open Escape Hermite
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : ℕ → Type} [∀ j, NormedAddCommGroup (K j)] [∀ j, InnerProductSpace ℂ (K j)]
    {J : Poly β κ → H} {T : ∀ j, H →ₗ[ℂ] K j}

theorem recurrence (hJ : Realizes J) (h : GaussianMoments B V)
    (hs : Energy.Symmetric B) (hp : 0 < V) (hw : Ward J B T) (u : Poly β κ) (k : ℕ) :
    let X := images J B V T u
    Tendsto (fun j =>
      ((k:ℝ)+1) * (d V X (k+1) j - d V X k j) + c V X k j - c V X (k+1) j) atTop
        (𝓝 0) := by
  have hv := hw _ _ (bounded_rung hJ h hs u k) (bounded_rung hJ h hs u (k+1))
  have hd := ((Complex.continuous_re.tendsto _).comp hv).div_const (V * Hermite.weight V k)
  rw [Complex.zero_re,zero_div] at hd
  refine hd.congr' (Eventually.of_forall fun j => ?_)
  simp only [Function.comp_def,Complex.sub_re,sub_div]
  change (⟪advanced J B V T u k j,images J B V T u (k+1) j⟫_ℂ).re / _ -
    (⟪images J B V T u k j,advanced J B V T u (k+1) j⟫_ℂ).re / _ = _
  rw [lower hJ hp,upper hJ hp]
  ring

theorem polynomial (hJ : Realizes J) (h : GaussianMoments B V)
    (hs : Energy.Symmetric B) (hp : 0 < V) (ht : ∀ j, Slices (T j))
    (hw : Ward J B T) (u : Poly β κ) :
    Tendsto (fun j => ‖T j (J u)‖) atTop (𝓝 0) := by
  have hz := trace_zero _ _ (d_pos hp _) (finite_mass hJ h hs hp ht u) (fun _ => rfl)
    (c_bound hp _) (recurrence hJ h hs hp hw u)
  have hv : Tendsto (fun j => ‖T j (J u)‖^2) atTop (𝓝 0) := by
    unfold d at hz
    simpa [images,Hermite.weight,rung] using hz
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto _).comp hv

#print axioms recurrence
#print axioms polynomial

end ADM.Split.Clock
