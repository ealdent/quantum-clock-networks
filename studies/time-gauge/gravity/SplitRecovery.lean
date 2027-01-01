import SplitRecoveryTransfer

/-! # Bounded corrections and the graph test for resolvents -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 700000
variable {β κ : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {x y : ℕ → H} {v : H}

variable {s : ℕ → ℝ} {B : Wave.Form β κ}

/-- No convergence is needed for a correction bounded in the original units. -/
theorem bounded_normalize {b : ℕ → H} (hs : Tendsto s atTop atTop)
    (hb : ∃ C : ℝ, ∀ᶠ j in atTop, ‖b j‖ ≤ C) :
    Tendsto (normalize s b) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hC,hs.eventually (eventually_gt_atTop 0),
    (hs.const_div_atTop C).eventually_lt_const he] with j hj ht hr
  rw [dist_zero_right,normalize,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos ht,mul_comm,← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right hj ht.le).trans_lt hr

theorem Graph.bounded_correction (hg : Graph J A x y) (hJ : Realizes J)
    (ha : Wave.Converges A B) (h : Moments (rescale s A) V)
    (hs : Tendsto s atTop atTop) (hx : Tendsto x atTop (𝓝 v)) (hv : v ≠ 0)
    {b : ℕ → H} (hb : ∃ C : ℝ, ∀ᶠ j in atTop, ‖b j‖ ≤ C) (z : ℕ → ℂ) :
    Tendsto (fun j => ‖y j - b j - z j • x j‖) atTop atTop :=
  hg.shifted_escape h hJ (centered_rescale ha hs) hs hx hv (bounded_normalize hs hb) z

/-- If the unscaled cutoff equation (Aⱼ − zⱼ)xⱼ = bⱼ has bounded right sides,
then every strong limit of its solutions is zero. This does not assert existence. -/
theorem forced_zero (hJ : Realizes J) (ha : Wave.Converges A B)
    (h : Moments (rescale s A) V) (hs : Tendsto s atTop atTop) (hx : Tendsto x atTop (𝓝 v))
    {b : ℕ → H} (hb : ∃ C : ℝ, ∀ᶠ j in atTop, ‖b j‖ ≤ C) (z : ℕ → ℂ)
    (hg : Graph J A x (fun j => b j + z j • x j)) :
    v = 0 := by
  by_contra hv
  have ht := hg.bounded_correction hJ ha h hs hx hv hb z
  simp only [add_sub_cancel_left,sub_self,norm_zero] at ht
  exact not_tendsto_nhds_of_tendsto_atTop ht 0 tendsto_const_nhds

/-- On the normalized scale, a converging solution for fixed forcing and fixed
spectral parameter forces both the solution limit and the forcing to vanish. -/
theorem normalized_forced_zero (hJ : Realizes J) (h : Moments A V) (h₁ : Centered A)
    (hx : Tendsto x atTop (𝓝 v)) (b : H) (z : ℂ)
    (hg : Graph J A x (fun j => b + z • x j)) :
    v = 0 ∧ b = 0 := by
  have hv : v = 0 := by
    by_contra hv
    apply hg.no_shifted_limit h hJ h₁ hx hv (fun _ => z) b
    simpa only [add_sub_cancel_right] using
      (tendsto_const_nhds (x:=b) (f:=(atTop : Filter ℕ)))
  have hy : Tendsto (fun j => b + z • x j) atTop (𝓝 b) := by
    simpa only [hv,smul_zero,add_zero] using (hx.const_smul z).const_add b
  have hw := hg.weak_zero h hJ h₁ hx hy.norm.isBoundedUnder_le.eventually_le b
  have he := tendsto_nhds_unique (hy.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=b))) hw
  exact ⟨hv,inner_self_eq_zero.mp he⟩

#print axioms bounded_normalize
#print axioms Graph.bounded_correction
#print axioms forced_zero
#print axioms normalized_forced_zero
end ADM.SplitWick.Recovery
