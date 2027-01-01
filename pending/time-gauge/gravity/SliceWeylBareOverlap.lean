import SliceWeylBareCollective

/-! # Quantitative obstruction for two moving mean-occupation budgets -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Bare
open Set Filter ADM.Quantum
open ADM.Quantum.TorusAtlas (Atlas)
open ADM.Quantum.TorusAtlas.Clip (Window)
open ADM.Quantum.LatticeCharge (Site)
open ADM.Quantum.Osgood (siteFreq siteFreq_pos clockU atPlanck)
open ADM.Quantum.Osgood.Pair
open ADM.Quantum.Osgood.Pair.Sample (Hilbert)
open ADM.Quantum.Osgood.Pair.Escape (few bounded project project_le project_apply
  project_inner project_idem project_mono mass_sum source source_mass sparse_test)
open ADM.Quantum.AntiWick.Infinite (AllMode AllOcc)
open ADM.Quantum.AntiWick.Infinite.Occupation (ParticleCap ModeBound TotalBound)
open scoped Topology InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
variable {x y : Hilbert} {s c a h t δ ε B M b r : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {n N L R : ℕ} {i : Site} {S : Finset Site}

/-- Both vectors may depend arbitrarily on the frame, time and Planck
scale. Only their mean occupation numbers enter this estimate. -/
theorem overlap_price (w : Window u a) (ρ : TorusQuantum.Width) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ x y : Hilbert, ‖x‖ = 1 → ‖y‖ = 1 →
      ∀ B M : ℝ, TotalBound x.val B → TotalBound y.val M →
        rate a δ * Real.log (1/h)^3 * ‖⟪y,run β ρ w x h t⟫_ℂ‖^2 ≤
          8*B + 2*M + 3 := by
  have hp := Escape.floor_pos a hd
  filter_upwards [transported w ρ,level_limit.eventually (cube_squeeze s u.branch a hd),
    Ioc_mem_nhdsGT zero_lt_one,level_limit.eventually (eventually_ge_atTop 1)]
    with h he hf hh hn β hm t ht ha x y hx hy B M hb hm'
  let q := run β ρ w x h t
  have hu : ‖q‖ = 1 := (run_norm β ρ w x h t).trans hx
  have hcount : (level h:ℝ)^15 * (min (Escape.floor a δ) 1 * ‖⟪y,q⟫_ℂ‖)^2 ≤
      8*B + 2*M + 3 := by
    by_cases hB : B ≤ (level h:ℝ)^15
    · have hi : ∀ i, ModeBound x.val i ((level h:ℝ)^15) :=
        fun i S => (hb.mode i S).trans hB
      have hg : debt (level h) s c t q ≤ 1/2 + 4*B := (he β hm x hx hi t ha).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (defects _ hx hb) (by norm_num)))
      have hc := overlap hu hy hm' (lt_min hp zero_lt_one)
        (fun i hi => (min_le_left _ _).trans (hf i hi t ht ha))
      linarith only [hc,hg]
    · have hM : 0 ≤ M := by simpa using hm' ∅
      have hl : min (Escape.floor a δ) 1 * ‖⟪y,q⟫_ℂ‖ ≤ 1 :=
        mul_le_one₀ (min_le_right _ _) (norm_nonneg _) ((norm_inner_le_norm _ _).trans_eq
          (by rw [hy,hu,mul_one]))
      refine (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by positivity) hl)).trans ?_
      linarith only [not_le.mp hB,show (0:ℝ) ≤ (level h:ℝ)^15 by positivity,hM]
  refine le_trans ?_ hcount
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (size_bound hh.1 hh.2 hn) (rate_pos a hd).le) (sq_nonneg _)).trans_eq ?_
  unfold rate q
  ring

theorem volume_limit : Tendsto (fun h : ℝ => Real.log (1/h)^3) (𝓝[>] 0) atTop := by
  simp only [one_div]
  exact (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
    (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)

theorem mean_weak (w : Window u a) (ρ : TorusQuantum.Width) (B M : ℝ)
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ x y : Hilbert, ‖x‖ = 1 → ‖y‖ = 1 →
      TotalBound x.val B → TotalBound y.val M →
        ‖⟪y,run β ρ w x h t⟫_ℂ‖ < ε := by
  have hp := rate_pos a hd
  filter_upwards [overlap_price w ρ hd,volume_limit.eventually
    (eventually_gt_atTop ((8*B+2*M+3) / (rate a δ * ε^2))),volume_limit.eventually
    (eventually_gt_atTop 0)] with h hc hl hlog β hm t ht ha x y hx hy hb hm'
  have h₁ := (div_lt_iff₀' (by positivity : 0 < rate a δ * ε^2)).mp hl
  rw [mul_right_comm] at h₁
  exact lt_of_pow_lt_pow_left₀ 2 he.le ((mul_lt_mul_iff_right₀ (mul_pos hp hlog)).mp
    ((hc β hm t ht ha x y hx hy B M hb hm').trans_lt h₁))

#print axioms overlap_price
#print axioms mean_weak
end ADM.Slice.Tidal.Fock.Bare
