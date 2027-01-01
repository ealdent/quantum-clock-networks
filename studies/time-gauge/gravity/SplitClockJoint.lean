import SplitClockReadout
import SplitCapBase

/-! # Joint clock constraints on full and finite gravitational actions -/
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

variable {ι : ℕ → Type} {χ Rj : ∀ j, ℓ²(ι j,H)}
    {L : ∀ j, Poly β κ → ℓ²(ι j,ℂ)} {s : ℕ → ℝ}

/-- Test the joint equation against the polynomial gravity core. The
component chart is conjugated on the clock side. Rj is the full residual
state, and L is the negative conjugate clock action on the tested slices. -/
structure Joint (J : Poly β κ → H) (B : ℕ → Op β κ) (χ : ∀ j, ℓ²(ι j,H))
    (L : ∀ j, Poly β κ → ℓ²(ι j,ℂ)) (Rj : ∀ j, ℓ²(ι j,H)) : Prop where
  symmetric : ∀ j u v,
    ⟪L j u,slice (χ j) (J v)⟫_ℂ = ⟪slice (χ j) (J u),L j v⟫_ℂ
  eqn : ∀ j u, slice (χ j) (J (B j u)) - L j u = slice (Rj j) (J u)

theorem Joint.constraint (h : Joint J B χ L Rj) :
    Constraint J B (fun j => slice (χ j)) L (fun j => ‖Rj j‖) where
  symmetry := h.symmetric
  nonneg _ := norm_nonneg _
  residual j u := by rw [h.eqn]; exact slice_le _ _

theorem Joint.escape (hc : Joint J B χ L Rj)
    (hJ : Realizes J) (h : GaussianMoments (rescale s B) V) (hs : Energy.Symmetric B)
    (hp : 0 < V) (hsp : ∀ j, 0 < s j) (hr : Tendsto (fun j => ‖Rj j‖ / s j) atTop (𝓝 0))
    (hχ : ∀ j, ‖χ j‖ ≤ 1) {w : ℕ → H} {v : H} (hv : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun j => ‖slice (χ j) (w j)‖) atTop (𝓝 0) :=
  hc.constraint.escape hJ h hs hp hsp hr (fun j => slice_slices (hχ j)) hv

open SplitADM Moment
variable {f : R} {J : CellPoly → H} {L : ∀ j, CellPoly → ℓ²(ι j,ℂ)}
    {w : ℕ → H} {v : H}

theorem normal_joint (hf : f ≠ 0) (hJ : Realizes J) (hχ : ∀ j, ‖χ j‖ ≤ 1)
    (hc : Joint J (W.action (normal f)) χ L Rj)
    (hr : Tendsto (fun j => ‖Rj j‖ / speed j) atTop (𝓝 0)) (hv : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun j => ‖slice (χ j) (w j)‖) atTop (𝓝 0) :=
  hc.escape hJ (normal_limit f) (W.symmetric _) (variance_pos hf) speed_pos hr hχ hv

theorem finite_joint (hf : f ≠ 0) (hJ : Realizes J) (hχ : ∀ j, ‖χ j‖ ≤ 1)
    (hc : Joint J (Finite.normalCut f) χ L Rj)
    (hr : Tendsto (fun j => ‖Rj j‖ / speed j) atTop (𝓝 0)) (hv : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun j => ‖slice (χ j) (w j)‖) atTop (𝓝 0) :=
  hc.escape hJ (Finite.gaussian f) (Finite.symmetric _) (variance_pos hf) speed_pos hr hχ hv

#print axioms Joint.constraint
#print axioms Joint.escape
#print axioms normal_joint
#print axioms finite_joint

end ADM.Split.Clock
