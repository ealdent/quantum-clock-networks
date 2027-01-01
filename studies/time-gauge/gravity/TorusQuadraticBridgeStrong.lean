import TorusQuadraticBridgeParticle
import TorusGravitonEscapeWeak

/-! Uniformity on occupation sectors, and strong convergence on the whole
neutral Hilbert space, for the same clipped oscillator dynamics. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}

open AntiWick.Infinite.Occupation (ParticleCap)
open Pair.Escape (bounded project project_apply project_le short)

def error (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (x : ↥neutral) (h t : ℝ) :=
  ‖clockU (atPlanck β h) ρ w t x - evolution (atPlanck β h) ρ w t x‖

theorem all_particles (w : Window u a) (ρ : TorusQuantum.Width)
    {N : ℝ → ℕ} (hn : Tendsto (fun h : ℝ => h * budget h (N h) ^ 19) (𝓝[>] 0) (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x : ↥neutral, ‖x‖ ≤ 1 → ParticleCap x.val (N h) →
      ∀ t, |t| ≤ a → error β ρ w x h t < ε := by
  obtain ⟨C,hC,h⟩ := particle_rate w ρ
  have hq := hn.const_mul C
  rw [mul_zero] at hq
  filter_upwards [self_mem_nhdsWithin,scale_infty.eventually (eventually_ge_atTop 1),
    hq.eventually (gt_mem_nhds (pow_pos he 36))] with r hr hs hb β hm x hx hc t ht
  have hh : (atPlanck β r).hbar = r := by
    rw [atPlanck_pos β (show 0 < r from hr),AntiWick.Infinite.Packet.Chart.quantum_hbar]
  have hz := h _ (Pair.at_matched hm r) (hh.symm ▸ hs) _ x hx hc t ht
  rw [hh] at hz
  exact lt_of_pow_lt_pow_left₀ 36 he.le (hz.trans_lt hb)

theorem uniform_particles (w : Window u a) (ρ : TorusQuantum.Width) (hm : Pair.Matched s β)
    {N : ℝ → ℕ} (hn : Tendsto (fun h : ℝ => h * budget h (N h) ^ 19) (𝓝[>] 0) (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x : ↥neutral, ‖x‖ ≤ 1 → ParticleCap x.val (N h) →
      ∀ t, |t| ≤ a → error β ρ w x h t < ε := by
  filter_upwards [all_particles w ρ hn he] with h hr
  exact hr β hm

theorem error_transfer (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (x y : ↥neutral) (h t : ℝ) :
    error β ρ w x h t ≤ error β ρ w y h t + 2 * ‖x-y‖ := by
  let U := clockU (atPlanck β h) ρ w t
  let V := evolution (atPlanck β h) ρ w t
  have he := (dist_triangle (U x) (U y) (V x)).trans (add_le_add le_rfl
    (dist_triangle (U y) (V y) (V x)))
  rw [U.isometry.dist_eq,V.isometry.dist_eq,dist_comm y x] at he
  simp only [dist_eq_norm] at he
  exact he.trans_eq (by change _ = ‖U y - V y‖ + 2 * ‖x-y‖; ring)

theorem all_unit (w : Window u a) (ρ : TorusQuantum.Width)
    {x : ↥neutral} (hx : ‖x‖ ≤ 1) :
    ∀ ε > (0:ℝ), ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t, |t| ≤ a → error β ρ w x h t < ε := by
  intro ε he
  obtain ⟨N,hN⟩ := short x (show 0 < ε/4 by positivity)
  let y := project (bounded N) x
  have hy : ‖y‖ ≤ 1 := (project_le _ _).trans hx
  have hc : ParticleCap y.val N := by
    intro μ h
    exact Classical.byContradiction fun hm =>
      h ((project_apply _ _ _).trans (if_neg (show μ ∉ bounded N from hm)))
  filter_upwards [all_particles w ρ (N:=fun _ => N) (budget_limit N) (half_pos he)]
    with h hb β hm t ht
  unfold error
  exact (error_transfer β ρ w x y h t).trans_lt (by
    have hh : ‖x-y‖ < ε/4 := hN
    have h₁ : error β ρ w y h t < ε/2 := hb β hm y hy hc t ht
    linarith only [hh,h₁])

theorem all_strong (w : Window u a) (ρ : TorusQuantum.Width) (x : ↥neutral)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t, |t| ≤ a → error β ρ w x h t < ε := by
  let c := (1 + ‖x‖)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hy : ‖(c:ℂ) • x‖ ≤ 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hc.le]
    exact (inv_mul_le_iff₀ (by positivity : 0 < 1 + ‖x‖)).mpr (by linarith)
  filter_upwards [all_unit w ρ hy (c*ε) (mul_pos hc he)] with h hb β hm t ht
  have hq := hb β hm t ht
  unfold error at hq ⊢
  rw [map_smul,map_smul,← smul_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg hc.le] at hq
  exact lt_of_mul_lt_mul_left hq hc.le

theorem strong (w : Window u a) (ρ : TorusQuantum.Width) (hm : Pair.Matched s β)
    (x : ↥neutral) : UniformZero (𝓝[>] 0) a (error β ρ w x) := by
  intro ε he
  filter_upwards [all_strong w ρ x he] with h hh t ht
  rw [abs_of_nonneg (show 0 ≤ error β ρ w x h t from norm_nonneg _)]
  exact hh β hm t ht

#print axioms all_particles
#print axioms all_strong
#print axioms uniform_particles
#print axioms error_transfer
#print axioms strong
end ADM.Quantum.Osgood.Quadratic
