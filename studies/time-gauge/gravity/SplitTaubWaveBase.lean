import SplitTraceWave
import SplitFlatStation
import SplitTaub

/-! # Necessary charges for nonlinear tangents and second-order approximate solutions -/
noncomputable section
namespace ADM.Split.TaubWave
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
open Dispersion (Nonalias cosMode oldSq newSq)
open TraceWave
open Laplace (normalEdge)
variable {n : ℕ} {k : ℤ} {y : ℝ → Raw n}

/-- Small residual after division by the square of the curve parameter.
For a regular solution curve the residual vanishes identically. -/
def Allows (C : E) (v : Raw n) : Prop :=
  ∃ y : ℝ → Raw n, y 0 = diagStep n ∧ HasDerivAt y v 0 ∧
    Tendsto (fun t => (grid n C).eval (y t) / t^2) (𝓝[≠] 0) (𝓝 0)

variable {C : E} {v : Raw n}

theorem of_zeros (hz : (grid n C).eval (diagStep n) = 0)
    (hl : ∀ x, (traced x (grid n C)).eval (diagStep n) = 0)
    (hy : y 0 = diagStep n) (hd : HasDerivAt y v 0)
    (he : ∃ᶠ t in 𝓝[≠] 0, (grid n C).eval (y t) = 0) :
    Allows C v := by
  refine ⟨y,hy,hd,?_⟩
  have hf := Taub.curve_limit hz hl hy hd
  rwa [Taub.curve_zero hz hl hy hd he] at hf

theorem of_curve (hy : y 0 = diagStep n) (hd : HasDerivAt y v 0)
    (he : ∀ᶠ t in 𝓝[≠] 0, (grid n C).eval (y t) = 0) : Allows C v := by
  refine ⟨y,hy,hd,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [he] with t ht using by rw [ht,zero_div]

theorem Allows.quadratic (h : Allows C v)
    (hz : (grid n C).eval (diagStep n) = 0)
    (hl : ∀ x, (traced x (grid n C)).eval (diagStep n) = 0) :
    (FlatPair.degree (diagStep n) 2 (grid n C)).eval v = 0 := by
  obtain ⟨_,hy,hd,he⟩ := h
  exact tendsto_nhds_unique (Taub.curve_limit hz hl hy hd) he

theorem old_zero (h : Allows (normal 1) v) :
    (FlatPair.degree (diagStep n) 2 (grid n (normal 1))).eval v = 0 :=
  h.quadratic FlatPair.flat_zero FlatPair.flat_linear

theorem edge_zero (h : Allows (normalEdge 1) v) :
    (FlatPair.degree (diagStep n) 2 (grid n (normalEdge 1))).eval v = 0 :=
  h.quadratic (Laplace.flat_zero _ _) Laplace.flat_linear

theorem old_necessary (hk : Nonalias n k) (δ ε a b τ : ℝ)
    (h : Allows (normal 1) (direction (a • cosMode n k δ) (b • cosMode n k ε) τ)) :
    6 * τ^2 = b^2 + oldSq (mesh n) k * a^2 :=
  (old_charge hk δ ε a b τ).mp (old_zero h)

theorem edge_necessary (hk : Nonalias n k) (δ ε a b τ : ℝ)
    (h : Allows (normalEdge 1) (direction (a • cosMode n k δ) (b • cosMode n k ε) τ)) :
    6 * τ^2 = b^2 + newSq (mesh n) k * a^2 :=
  (edge_charge hk δ ε a b τ).mp (edge_zero h)

#print axioms of_zeros
#print axioms of_curve
#print axioms Allows.quadratic
#print axioms old_zero
#print axioms edge_zero
#print axioms old_necessary
#print axioms edge_necessary

end ADM.Split.TaubWave
