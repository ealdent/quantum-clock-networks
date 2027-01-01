import SliceWeylBareOverlap

/-! # Uniform norm separation for moving input and output states -/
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

theorem distance_bound (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {z : ℂ} (hz : ‖z‖ = 1)
    (h : ‖⟪x,y⟫_ℂ‖ < ε/2) : |‖x - z • y‖ - Real.sqrt 2| < ε := by
  have h₁ : |(⟪x,z • y⟫_ℂ).re| < ε/2 := (Complex.abs_re_le_norm _).trans_lt
    (by rw [inner_smul_right,norm_mul,hz,one_mul]; exact h)
  have h₂ : |‖x - z • y‖^2 - 2| < ε := by
    rw [norm_sub_sq (𝕜:=ℂ),hx,norm_smul,hz,hy,RCLike.re_to_complex,abs_lt]
    obtain ⟨ha,hb⟩ := abs_lt.mp h₁
    constructor <;> linarith only [ha,hb]
  have hs : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  have hh : 1 ≤ |‖x - z • y‖ + Real.sqrt 2| :=
    (hs.trans (le_add_of_nonneg_left (norm_nonneg _))).trans (le_abs_self _)
  refine (le_mul_of_one_le_right (abs_nonneg _) hh).trans_lt ?_
  rw [← abs_mul,show (‖x - z • y‖ - Real.sqrt 2) * (‖x - z • y‖ + Real.sqrt 2) =
    ‖x - z • y‖^2 - (Real.sqrt 2)^2 by ring,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  exact h₂

/-- Both vectors can vary freely, including their momentum distributions. -/
theorem mean_distance (w : Window u a) (ρ : TorusQuantum.Width) (B M : ℝ)
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ x y : Hilbert, ‖x‖ = 1 → ‖y‖ = 1 →
      TotalBound x.val B → TotalBound y.val M → ∀ z : ℂ, ‖z‖ = 1 →
        |‖run β ρ w x h t - z • y‖ - Real.sqrt 2| < ε := by
  filter_upwards [mean_weak w ρ B M hd (half_pos he)] with h hh β hm t ht ha x y hx hy hb hm' z hz
  apply distance_bound ((run_norm β ρ w x h t).trans hx) hy hz
  rw [norm_inner_symm]
  exact hh β hm t ht ha x y hx hy hb hm'

theorem cap_distance (w : Window u a) (ρ : TorusQuantum.Width) (N L : ℕ)
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ x y : Hilbert, ‖x‖ = 1 → ‖y‖ = 1 →
      ParticleCap x.val N → ParticleCap y.val L → ∀ z : ℂ, ‖z‖ = 1 →
        |‖run β ρ w x h t - z • y‖ - Real.sqrt 2| < ε := by
  filter_upwards [mean_distance w ρ N L hd he] with h hh β hm t ht ha x y hx hy hb hm'
  exact hh β hm t ht ha x y hx hy (hb.total hx) (hm'.total hy)

/-- For each accuracy, the permitted mean number in each state can in fact
be a small positive multiple of the logarithmic volume. -/
theorem growing_distance (w : Window u a) (ρ : TorusQuantum.Width)
    (hd : 0 < δ) (he : 0 < ε) :
    ∃ k > (0:ℝ), ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ x y : Hilbert, ‖x‖ = 1 → ‖y‖ = 1 →
      TotalBound x.val (k * Real.log (1/h)^3) → TotalBound y.val (k * Real.log (1/h)^3) →
      ∀ z : ℂ, ‖z‖ = 1 → |‖run β ρ w x h t - z • y‖ - Real.sqrt 2| < ε := by
  let k := rate a δ * (ε/2)^2 / 20
  have hp := rate_pos a hd
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k,hk,?_⟩
  filter_upwards [overlap_price w ρ hd,volume_limit.eventually (eventually_gt_atTop (1/k))]
    with h hc hl β hm t ht ha x y hx hy hb hm' z hz
  apply distance_bound ((run_norm β ρ w x h t).trans hx) hy hz
  rw [norm_inner_symm]
  have hlog := lt_trans (by positivity : 0 < 1/k) hl
  have h₁ := (div_lt_iff₀' hk).mp hl
  apply lt_of_pow_lt_pow_left₀ 2 (half_pos he).le
  apply (mul_lt_mul_iff_right₀ (mul_pos hp hlog)).mp
  refine (hc β hm t ht ha x y hx hy _ _ hb hm').trans_lt ?_
  unfold k at h₁ ⊢
  linarith only [h₁]

#print axioms mean_distance
#print axioms cap_distance
#print axioms growing_distance
end ADM.Slice.Tidal.Fock.Bare
