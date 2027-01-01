import TorusQuadraticSingularHigh

/-! The two iterated limits of a one-site vacuum probability have different
values. This already excludes every countably additive Fock occupation law. -/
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



theorem gain_eventually (s : ℝ) (hc : c ≠ 0) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ i, (n:ℝ) ≤ siteFreq i → R < |gain s c i| := by
  let d := |(-4/c) * Real.exp (-s)|
  have hd : 0 < d := abs_pos.mpr (mul_ne_zero (div_ne_zero (by norm_num) hc) (Real.exp_pos _).ne')
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (R/d))]
    with n hn i hi
  rw [gain,abs_mul,abs_of_pos (siteFreq_pos i)]
  exact ((div_lt_iff₀' hd).mp hn).trans_le (mul_le_mul_of_nonneg_left hi hd.le)

theorem single_limit (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (i : Site) (ht : |t| ≤ a) :
    Tendsto (fun h => ‖empty i (Pair.state β ρ w h t)‖^2) (𝓝[>] 0)
      (𝓝 (1 - ‖v (gain s c i) t‖^2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Pair.local_limit w ρ hm i 0 0 ε hε] with h hh
  rw [Real.dist_eq,← empty_entry]
  have he := (Complex.abs_re_le_norm _).trans_lt (hh t ht)
  simpa only [Pair.solution,pow_zero,mul_one,Complex.sub_re,Complex.ofReal_re] using he

theorem high_limit (s : ℝ) (hc : c ≠ 0) (t : ℝ) :
    Tendsto (fun n => 1 - ‖v (gain s c (high n)) t‖^2) atTop (𝓝 (1 - Real.tanh t ^ 2)) := by
  have hv : Tendsto (fun n => v (gain s c (high n)) t) atTop (𝓝 (-(Real.tanh t:ℂ))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [gain_eventually s hc (2/ε)] with n hn
    rw [dist_eq_norm]
    refine (Pair.v_bound (Pair.gain_ne hc s _) t).trans_lt ?_
    rw [div_lt_iff₀ (abs_pos.mpr (Pair.gain_ne hc s _))]
    exact (div_lt_iff₀' hε).mp (hn _ (high_bound n))
  simpa only [norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    (tendsto_const_nhds (x:=(1:ℝ))).sub (hv.norm.pow 2)

theorem single_gap (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, δ ≤ |t| → |t| ≤ a →
      (Pair.Escape.floor a δ)^2 / 2 < 1 - ‖empty (high n) (Pair.state β ρ w h t)‖^2 := by
  have h0 := floor_pos a hd
  filter_upwards [gain_eventually s u.branch (2 / Pair.Escape.floor a δ)] with n hn
  filter_upwards [Pair.local_limit w ρ hm (high n) 0 0
    ((Pair.Escape.floor a δ)^2 / 2) (by positivity)] with h hh t hδ ht
  rw [← empty_entry]
  have he := (Complex.abs_re_le_norm _).trans_lt (hh t ht)
  simp only [Pair.solution,pow_zero,mul_one,Complex.sub_re,Complex.ofReal_re] at he
  have hv := pow_le_pow_left₀ h0.le (wave_floor hd (hn _ (high_bound n)).le hδ ht) 2
  linarith only [hv,(abs_lt.mp he).2]

theorem no_diagonal {ι : Type*} {l : Filter ι} [l.NeBot] {H T : ι → ℝ}
    (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (hH : Tendsto H l (𝓝[>] 0)) (hd : 0 < δ)
    (ht : ∀ᶠ r in l, δ ≤ |T r| ∧ |T r| ≤ a)
    {p : AllOcc → ℝ} (hn : ∀ μ, 0 ≤ p μ) (hp : HasSum p 1) :
    ¬ ∀ i : Site, Tendsto (fun r => ‖empty i (Pair.state β ρ w (H r) (T r))‖^2)
      l (𝓝 (vacancy {i} p)) := by
  intro hi
  have hv := high_vacates.vacancy_limit hn hp
  have h₀ := floor_pos a hd
  obtain ⟨n,hh,he⟩ := ((single_gap w ρ hm hd).and
    (hv.eventually (lt_mem_nhds (sub_lt_self _ (by positivity :
      0 < (Pair.Escape.floor a δ)^2 / 2))))).exists
  obtain ⟨r,hr,hu,hg⟩ := ((hH.eventually hh).and
    (ht.and ((hi (high n)).eventually (lt_mem_nhds he)))).exists
  linarith only [hr _ hu.1 hu.2,hg]

#print axioms single_limit
#print axioms high_limit
#print axioms single_gap
#print axioms no_diagonal
end ADM.Quantum.Osgood.Quadratic.Singular
