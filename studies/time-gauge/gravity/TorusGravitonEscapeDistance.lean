import TorusGravitonEscapeCompact

/-! # No strong Fock limit even along moving times and arbitrary phases -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Escape
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc End neutral vacuum Space)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 700000
variable {i j : Site} {N M n m : ℕ} {x : ↥neutral} {z : ℂ} {μ : AllOcc}
  {s c a h t δ ε b : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

theorem distances (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    {K : Set ↥neutral} (hK : IsCompact K) (hd : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ z : ℂ, ‖z‖ = 1 →
      ∀ y ∈ K, |‖y-z • state β ρ w h t‖^2 - (‖y‖^2+1)| < ε := by
  filter_upwards [compact_weak_zero w ρ hm hK hd (half_pos hε)] with h hh t hδ ht z hz y hy
  have h₁ := (Complex.abs_re_le_norm _).trans_lt (hh t hδ ht z hz y hy)
  obtain ⟨ha,hb⟩ := abs_lt.mp h₁
  rw [norm_sub_sq (𝕜:=ℂ),phase_unit _ _ _ _ _ hz,one_pow,RCLike.re_to_complex,abs_lt]
  constructor <;> linarith only [ha,hb]

theorem separated (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (y : ↥neutral) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ z : ℂ, ‖z‖ = 1 →
      1/2 < dist (z • state β ρ w h t) y := by
  filter_upwards [distances w ρ hm (isCompact_singleton (x:=y)) hd
    (show (0:ℝ) < 1/2 by norm_num)] with h hh t hδ ht z hz
  have h₁ := (abs_lt.mp (hh t hδ ht z hz y (mem_singleton _))).1
  rw [dist_comm,dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  linarith only [h₁,sq_nonneg ‖y‖]

theorem no_strong_limit {ι : Type*} {l : Filter ι} [l.NeBot] {H T : ι → ℝ} {Z : ι → ℂ}
    (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (hH : Tendsto H l (𝓝[>] 0)) (hd : 0 < δ)
    (ht : ∀ᶠ r in l, δ ≤ |T r| ∧ |T r| ≤ a ∧ ‖Z r‖ = 1) (y : ↥neutral) :
    ¬ Tendsto (fun r => Z r • state β ρ w (H r) (T r)) l (𝓝 y) := by
  intro hy
  have hlow := hH.eventually (separated w ρ hm y hd)
  have hnear := hy.eventually (Metric.ball_mem_nhds y (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨r,⟨ht₁,ht₂,hz⟩,hb,hc⟩ := (ht.and (hlow.and hnear)).exists
  exact (not_lt.mpr (hb _ ht₁ ht₂ _ hz).le) (Metric.mem_ball.mp hc)

#print axioms distances
#print axioms separated
#print axioms no_strong_limit

end ADM.Quantum.Osgood.Pair.Escape
