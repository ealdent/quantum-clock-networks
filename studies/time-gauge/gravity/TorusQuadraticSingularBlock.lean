import TorusQuadraticSingularSingle
import TorusQuadraticSingularSource

/-! Finite site windows detect the whole loss of Fock probability in the iterated limit.
Each window is fixed before taking the small Planck constant limit. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Singular
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc End neutral vacuum Space)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Pair (left right restricted restricted_apply E_coord seated seated_cover down down_norm
  unitEntry state unit gain v Matched)
open Pair.Escape (project project_apply project_inner project_idem project_le project_distance
  mass_sum high high_injective high_bound floor_pos wave_floor approximate)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000

variable {i j : Site} {N M n m : ℕ} {x : ↥neutral} {z : ℂ} {μ : AllOcc}
  {s c a h t δ ε b : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S A : Finset Site}


theorem band_bound (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (hd : 0 < δ) (he : 0 < ε)
    (hn : ∀ i, (n:ℝ) ≤ siteFreq i → 2 / Pair.Escape.floor a δ < |gain s c i|)
    (hn' : 1 < (n:ℝ) * (Pair.Escape.floor a δ * ε / 2)^2) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, δ ≤ |t| → |t| ≤ a →
      ‖clear (band n) (Pair.state β ρ w h t)‖ < ε := by
  let b := Pair.Escape.floor a δ
  have hb : 0 < b := floor_pos a hd
  have hA : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i ∈ band n, ∃ M : ℕ, ∀ t : ℝ, |t| ≤ a →
      ‖down i M (Pair.state β ρ w h t) -
        v (gain s c i) t • Pair.state β ρ w h t‖ ≤ b*ε/2 := by
    refine (eventually_all_finset (band n)).mpr fun i _ => ?_
    obtain ⟨M,hu⟩ := approximate w ρ hm i (show 0 < b*ε/2 by positivity)
    filter_upwards [hu] with h hh using ⟨M,hh⟩
  filter_upwards [hA] with h hh t hδ ht
  refine clear_bound (band n) (Pair.unit β ρ w h t) hb he (by rw [band_card]; exact hn') ?_
  intro i hi
  obtain ⟨M,hM⟩ := hh i hi
  exact ⟨M,_,wave_floor hd (hn _ (band_freq hi)).le hδ ht,hM t ht⟩

theorem band_small (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, δ ≤ |t| → |t| ≤ a →
      ‖clear (band n) (Pair.state β ρ w h t)‖ < ε := by
  have hb := floor_pos a hd
  filter_upwards [gain_eventually s u.branch (2 / Pair.Escape.floor a δ),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (1 / (Pair.Escape.floor a δ * ε / 2)^2))] with n hn hn'
  exact band_bound w ρ hm hd he hn ((div_lt_iff₀ (by positivity)).mp hn')

variable {ι : Type*} {l : Filter ι} [l.NeBot] {H T : ι → ℝ} {L : ℕ → ℝ}

theorem local_zero (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (hH : Tendsto H l (𝓝[>] 0)) (hd : 0 < δ)
    (ht : ∀ᶠ r in l, δ ≤ |T r| ∧ |T r| ≤ a)
    (hL : ∀ n, Tendsto (fun r => ‖clear (band n) (Pair.state β ρ w (H r) (T r))‖^2)
      l (𝓝 (L n))) : Tendsto L atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun r hr => Eventually.of_forall fun n =>
      hr.trans_le (ge_of_tendsto (hL n) (Eventually.of_forall fun _ => sq_nonneg _))
  intro ε hε
  have hs := Real.sqrt_pos.mpr (half_pos hε)
  filter_upwards [band_small w ρ hm hd hs] with n hn
  refine lt_of_le_of_lt (le_of_tendsto (hL n) ?_) (half_lt_self hε)
  filter_upwards [ht,hH.eventually hn] with r hr he
  exact (pow_le_pow_left₀ (norm_nonneg _) (he _ hr.1 hr.2).le 2).trans_eq
    (Real.sq_sqrt (half_pos hε).le)

/-- Domination just on this countable sequence of projections rules out
even a nonzero subprobability distribution on finite occupations. -/
theorem no_normal_part (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (hH : Tendsto H l (𝓝[>] 0)) (hd : 0 < δ)
    (ht : ∀ᶠ r in l, δ ≤ |T r| ∧ |T r| ≤ a)
    (hL : ∀ n, Tendsto (fun r => ‖clear (band n) (Pair.state β ρ w (H r) (T r))‖^2)
      l (𝓝 (L n)))
    {p : AllOcc → ℝ} {M₀ : ℝ} (hn : ∀ μ, 0 ≤ p μ) (hp : HasSum p M₀)
    (hdom : ∀ n, vacancy (band n) p ≤ L n) : M₀ ≤ 0 :=
  le_of_tendsto_of_tendsto' (band_vacates.vacancy_limit hn hp)
    (local_zero w ρ hm hH hd ht hL) hdom

#print axioms band_bound
#print axioms band_small
#print axioms local_zero
#print axioms no_normal_part
end ADM.Quantum.Osgood.Quadratic.Singular
