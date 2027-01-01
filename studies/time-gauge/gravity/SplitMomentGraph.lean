import SplitMoment

/-! # Sharp escape for the growing ADM grids in every completion -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Cost
open SplitWick.Wave.Cube (Frequency side)
variable {n : ℕ}
open Grid (gram)
attribute [local irreducible] kinetic potential cell A
open Recovery
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : CellPoly → H} {f : R} {x y b : ℕ → H} {v w : H}

/-- The input may have arbitrary support and depend on the cutoff. The bound
holds eventually for *all* scalar shifts and even after subtracting a term
with a strong limit on the fluctuation scale. -/
theorem uniform_lower (hf : f ≠ 0) (hJ : Realizes J)
    (hg : Graph J (W.action (normal f)) x y)
    (hx : Tendsto x atTop (𝓝 v)) (hb : Tendsto (normalize speed b) atTop (𝓝 w))
    {r : ℝ} (hr : r < Real.sqrt (variance f) * ‖v‖) :
    ∀ᶠ j in atTop, ∀ z : ℂ, r < ‖y j - b j - z • x j‖ / speed j :=
  hg.shifted_ratio (normalized_moments hf) hJ (centered_rescale (W.converges _) speed_top)
    speed_top hx hb hr

theorem sharp (hf : f ≠ 0) (hJ : Realizes J) (v : H) :
    ∃ u : ℕ → CellPoly, Tendsto (fun j => J (u j)) atTop (𝓝 v) ∧
      Tendsto (fun j => ‖J (A f j (u j))‖) atTop (𝓝 (Real.sqrt (variance f) * ‖v‖)) ∧
      ∀ w : H, Tendsto (fun j => ⟪J (A f j (u j)),w⟫_ℂ) atTop (𝓝 0) :=
  (moments hf).sharp_weak hJ (centered f) v

theorem divergence (hf : f ≠ 0) (hJ : Realizes J)
    (hg : Graph J (W.action (normal f)) x y)
    (hx : Tendsto x atTop (𝓝 v)) (hv : v ≠ 0) (z : ℕ → ℂ) :
    Tendsto (fun j => ‖y j - z j • x j‖) atTop atTop :=
  hg.obstruction hJ (W.converges _) (normalized_moments hf) speed_top hx hv z

theorem constraint (hf : f ≠ 0) (hJ : Realizes J)
    (hx : Tendsto x atTop (𝓝 v)) (hb : ∃ D : ℝ, ∀ᶠ j in atTop, ‖b j‖ ≤ D)
    (z : ℕ → ℂ) (hg : Graph J (W.action (normal f)) x (fun j => b j + z j • x j)) :
    v = 0 :=
  forced_zero hJ (W.converges _) (normalized_moments hf) speed_top hx hb z hg

#print axioms uniform_lower
#print axioms sharp
#print axioms divergence
#print axioms constraint

end ADM.Split.Moment
