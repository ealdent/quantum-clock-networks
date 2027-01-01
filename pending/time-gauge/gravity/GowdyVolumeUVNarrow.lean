import GowdyVolumeUVReverseBand
import GowdyArealFourierBase

/-! # Narrow packets for evaluation at a signed homogeneous momentum

A shrinking sequence of normalized packets detects the value of a
continuous section at its centre. The comparison in the ambient space
uses the same packet for the section and the constant fibre.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVNarrow
open Filter MeasureTheory Set
open History (Kin)
open ArealFourier (tensor tensor_norm tensor_ae)
open scoped Topology
set_option maxHeartbeats 650000

/-- Use the prescribed momentum interval intersected with closed balls
of radius one over the index plus one. -/
theorem narrow {l p u : ℝ} (hl : l < p) (hu : p < u) :
    ∃ g : ℕ → Weyl.H, (∀ n, ‖g n‖ = 1) ∧
      (∀ n, ∀ᵐ q : ℝ, q ∉ Icc l u → g n q = 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ q : ℝ, ε ≤ |q-p| → g n q = 0) := by
  let r (n : ℕ) := 1 / ((n:ℝ)+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  have hi (n : ℕ) : max l (p-r n) < min u (p+r n) :=
    (max_lt hl (sub_lt_self p (hr n))).trans (lt_min hu (lt_add_of_pos_right _ (hr n)))
  choose g hg hs using fun n => VolumeUV.packet_exists (hi n)
  refine ⟨g,hg,?_,?_⟩
  · intro n
    filter_upwards [hs n] with q hq h
    exact hq (fun h' => h ⟨(le_max_left _ _).trans h'.1,h'.2.trans (min_le_left _ _)⟩)
  intro ε hε
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually_lt_const hε] with n hn
  filter_upwards [hs n] with q hq h
  apply hq
  intro h'
  have h₁ := (le_max_right _ _).trans h'.1
  have h₂ := h'.2.trans (min_le_right _ _)
  exact (h.trans ((abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩) :
    |q-p| ≤ r n)).not_gt hn

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {p : ℝ} {g : ℕ → Weyl.H}

/-- The fibre may be unbounded away from the selected momentum. -/
theorem narrow_tensor (hg : ∀ n, ‖g n‖ = 1)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ q : ℝ, ε ≤ |q-p| → g n q = 0)
    {Y : ℝ → E} (hc : ContinuousAt Y p) {X : ℕ → Kin E}
    (hx : ∀ n, ∀ᵐ q : ℝ, X n q = g n q • Y q) :
    Tendsto (fun n => ‖X n - tensor (g n) (Y p)‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos hε)
  filter_upwards [hs δ hδ] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt (b := ε/2 * ‖g n‖) ?_ (by rw [hg,mul_one]; exact half_lt_self hε)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (X n) (tensor (g n) (Y p)),hx n,tensor_ae (g n) (Y p),hn]
    with q h₁ h₂ h₃ h₄
  rw [h₁,Pi.sub_apply,h₂,h₃,← smul_sub,norm_smul,mul_comm]
  rcases lt_or_ge |q-p| δ with hq|hq
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [← dist_eq_norm]
    exact (hd (by rw [Real.dist_eq]; exact hq)).le
  rw [h₄ hq,norm_zero,mul_zero,mul_zero]

theorem narrow_tendsto (hg : ∀ n, ‖g n‖ = 1)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ q : ℝ, ε ≤ |q-p| → g n q = 0)
    {Y : ℝ → E} (hc : ContinuousAt Y p) {X : ℕ → Kin E}
    (hx : ∀ n, ∀ᵐ q : ℝ, X n q = g n q • Y q) :
    Tendsto (fun n => ‖X n‖^2) atTop (𝓝 (‖Y p‖^2)) := by
  suffices ht : Tendsto (fun n => ‖X n‖) atTop (𝓝 ‖Y p‖) from ht.pow 2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(narrow_tensor hg hs hc hx).eventually_lt_const hε] with n hn
  have h := abs_norm_sub_norm_le (X n) (tensor (g n) (Y p))
  rw [tensor_norm,hg,one_mul] at h
  rw [Real.dist_eq]
  exact h.trans_lt hn

#print axioms narrow
#print axioms narrow_tensor
#print axioms narrow_tendsto

end ADM.Gowdy.VolumeUVNarrow
