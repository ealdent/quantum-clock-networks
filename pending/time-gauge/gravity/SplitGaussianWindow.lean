import SplitGaussianWindowDual

/-! # Long-window collapse in the original time variable -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Finset Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000
set_option maxRecDepth 2500
variable {β κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {s e τ : ℕ → ℝ} {t : ℝ}
  {U : ℕ → ℝ → Slice.Pair.Op H}

variable {R D η : ℝ} {n : ℕ} {K : Set H}

variable {a b : ℕ → ℝ} {w : ℕ → H} {α : ℕ → ℝ → ℂ}

theorem Generates.survival_collapse (hu : Generates J A e U) (hJ : Realizes J)
    (ha : Energy.Symmetric A) (hs : ∀ j, 0 < s j) (h : GaussianMoments (rescale s A) V)
    (hV : 0 < V) (v : H) (hl : Tendsto (fun j => (b j-a j)*s j) atTop atTop) :
    Tendsto (fun j => window (U j) v v (a j) (b j)) atTop (𝓝 0) :=
  hu.window_collapse hJ ha hs h hV v (C:=‖v‖) (fun _ => le_rfl) hl

variable [CompleteSpace H]

/-- No choice of measurable weights bounded by one can keep a nonzero
time-averaged vector over windows growing in microscopic units. -/
theorem Generates.coherent_compact (hu : Generates J A e U) (hJ : Realizes J)
    (ha : Energy.Symmetric A) (hs : ∀ j, 0 < s j) (h : GaussianMoments (rescale s A) V)
    (hV : 0 < V) (hK : IsCompact K) (hw : ∀ j, w j ∈ K)
    (hm : ∀ j, Measurable (α j)) (hn : ∀ j t, ‖α j t‖ ≤ 1)
    (hl : Tendsto (fun j => (b j-a j)*s j) atTop atTop) :
    Tendsto (fun j => coherent_mean (U j) (w j) (a j) (b j) (α j)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨L,_,hL⟩ := hu.coherent_uniform hJ ha hs h hV hK (half_pos hε)
  filter_upwards [hL,hl.eventually (eventually_ge_atTop L)] with j hj hj'
  rw [dist_zero_right]
  exact (hj _ _ hj' _ (hw j) _ (hm j) (hn j)).trans_lt (half_lt_self hε)

theorem Generates.coherent_collapse (hu : Generates J A e U) (hJ : Realizes J)
    (ha : Energy.Symmetric A) (hs : ∀ j, 0 < s j) (h : GaussianMoments (rescale s A) V)
    (hV : 0 < V) (v : H)
    (hm : ∀ j, Measurable (α j)) (hn : ∀ j t, ‖α j t‖ ≤ 1)
    (hl : Tendsto (fun j => (b j-a j)*s j) atTop atTop) :
    Tendsto (fun j => coherent_mean (U j) v (a j) (b j) (α j)) atTop (𝓝 0) :=
  hu.coherent_compact hJ ha hs h hV (isCompact_singleton (x:=v)) (fun _ => rfl) hm hn hl

#print axioms Generates.survival_collapse
#print axioms Generates.coherent_compact
#print axioms Generates.coherent_collapse
end ADM.SplitWick.Recovery
