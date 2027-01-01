import TorusGravitonEscapeHigh

/-! # Escape from every uniformly bounded number of distinct modes -/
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

theorem approximate (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (i : Site) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ a →
      ‖down i M (state β ρ w h t) - v (gain s c i) t • state β ρ w h t‖ ≤ ε := by
  let g := gain s c i
  have hs := v_squeeze (gain_ne u.branch s i)
  have hc : Continuous (v g) := continuous_iff_continuousAt.mpr fun t => (hs.motion t).continuousAt
  have h₀ : (0:ℝ) ∈ Icc (-a) a := abs_le.mp (by simpa using w.pos.le)
  obtain ⟨t₀,_,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h₀⟩ hc.norm.continuousOn
  obtain ⟨M,hM⟩ := exists_pow_lt_of_lt_one (half_pos (sq_pos_of_pos hε)) (hs.inside t₀)
  let η := ε^2/2 / (3*(M:ℝ)+1)
  have hp : 0 < η := by unfold η; positivity
  have hm' : 3*(M:ℝ)*η ≤ ε^2/2 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp.le).trans_eq
      (mul_div_cancel₀ _ (by positivity : 3*(M:ℝ)+1 ≠ 0))
  refine ⟨M,?_⟩
  filter_upwards [down_limit w ρ hm i M η hp] with h hh t ht
  have hr : ‖v g t‖ ^ (2*M+2) ≤ ε^2/2 := by
    rw [show 2*M+2 = M+(M+2) by omega,pow_add]
    exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) (hs.inside t).le)).trans
      ((pow_le_pow_left₀ (norm_nonneg _) (hmax (abs_le.mp ht)) M).trans hM.le)
  refine le_of_sq_le_sq ((hh t ht).trans ?_) hε.le
  exact (add_le_add hr hm').trans_eq (add_halves _)

theorem escape (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (N : ℕ) (hd : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, δ ≤ |t| → |t| ≤ a →
      ‖project (few N) (state β ρ w h t)‖ < ε := by
  let b := floor a δ
  have hb : 0 < b := floor_pos a hd
  obtain ⟨L,hL⟩ := exists_nat_gt (((N:ℝ)+2)/(b*ε/2)^2)
  obtain ⟨S,hS,hv⟩ := many s u.branch a hd L
  have hS' : ((N:ℝ)+2) < (S.card:ℝ) * (b*ε/2)^2 := by
    rw [hS]
    exact (div_lt_iff₀ (by positivity)).mp hL
  have hA : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i ∈ S, ∃ M : ℕ, ∀ t : ℝ, |t| ≤ a →
      ‖down i M (state β ρ w h t) - v (gain s c i) t • state β ρ w h t‖ ≤ b*ε/2 := by
    refine (eventually_all_finset S).mpr fun i _ => ?_
    obtain ⟨M,hu⟩ := approximate w ρ hm i (show 0 < b*ε/2 by positivity)
    filter_upwards [hu] with h hh using ⟨M,hh⟩
  filter_upwards [hA] with h hh t hδ ht
  refine sparse_bound N S (unit β ρ w h t) hb hε hS' ?_
  intro i hi
  obtain ⟨M,hM⟩ := hh i hi
  exact ⟨M,_,hv i hi t hδ ht,hM t ht⟩

#print axioms approximate
#print axioms escape

end ADM.Quantum.Osgood.Pair.Escape
