import TorusQuadraticTwoPointParticle

/-! # Uniform strong comparison of two-time motion on compact input sets -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.TwoPoint
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral Space End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Noise (meter)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L r p : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S A : Finset Site} {l : ℝ}
  {x : ↥neutral}


open Pair.Escape (bounded project project_apply project_le short)

theorem error_transfer (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (x y : ↥neutral) (h r t : ℝ) :
    error β ρ w x h r t ≤ error β ρ w y h r t + 2 * ‖x-y‖ := by
  let U := between (clockU (atPlanck β h) ρ w) r t
  let V := between (evolution (atPlanck β h) ρ w) r t
  have he := (dist_triangle (U x) (U y) (V x)).trans (add_le_add le_rfl
    (dist_triangle (U y) (V y) (V x)))
  rw [U.isometry.dist_eq,V.isometry.dist_eq,dist_comm y x] at he
  simp only [dist_eq_norm] at he
  exact he.trans_eq (by change _ = ‖U y - V y‖ + 2 * ‖x-y‖; ring)

theorem all_unit (w : Window u a) (ρ : TorusQuantum.Width)
    {x : ↥neutral} (hx : ‖x‖ ≤ 1) :
    ∀ ε > (0:ℝ), ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ r t, |r| ≤ a → |t| ≤ a → error β ρ w x h r t < ε := by
  intro ε he
  obtain ⟨N,hN⟩ := short x (show 0 < ε/4 by positivity)
  let y := project (bounded N) x
  have hy : ‖y‖ ≤ 1 := (project_le _ _).trans hx
  have hc : ParticleCap y.val N := by
    intro μ h
    exact Classical.byContradiction fun hm =>
      h ((project_apply _ _ _).trans (if_neg (show μ ∉ bounded N from hm)))
  filter_upwards [all_particles w ρ (N:=fun _ => N) (budget_limit N) (half_pos he)]
    with h hb β hm r t hr ht
  unfold error
  exact (error_transfer β ρ w x y h r t).trans_lt (by
    have hh : ‖x-y‖ < ε/4 := hN
    have h₁ : error β ρ w y h r t < ε/2 := hb β hm y hy hc r t hr ht
    linarith only [hh,h₁])

theorem all_strong (w : Window u a) (ρ : TorusQuantum.Width) (x : ↥neutral)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ r t, |r| ≤ a → |t| ≤ a → error β ρ w x h r t < ε := by
  let c := (1 + ‖x‖)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hy : ‖(c:ℂ) • x‖ ≤ 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hc.le]
    exact (inv_mul_le_iff₀ (by positivity : 0 < 1 + ‖x‖)).mpr (by linarith)
  filter_upwards [all_unit w ρ hy (c*ε) (mul_pos hc he)] with h hb β hm r t hr ht
  have hq := hb β hm r t hr ht
  unfold error at hq ⊢
  rw [map_smul,map_smul,← smul_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg hc.le] at hq
  exact lt_of_mul_lt_mul_left hq hc.le


/-- Compactness is only required of the actual input set. Neither family
of backward propagated input vectors must lie in a fixed compact set. -/
theorem strong_compact (w : Window u a) (ρ : TorusQuantum.Width) {K : Set ↥neutral}
    (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ r t, |r| ≤ a → |t| ≤ a → error β ρ w x h r t < ε := by
  obtain ⟨R,_,hR,hcov⟩ := hK.finite_cover_balls (show 0 < ε/4 by positivity)
  have hf := (eventually_all_finite hR).mpr (fun x _ => all_strong w ρ x (half_pos he))
  filter_upwards [hf] with h hh β hm x hx r t hr ht
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx)
  have hd := Metric.mem_ball.mp hxy
  rw [dist_eq_norm] at hd
  exact (error_transfer β ρ w x y h r t).trans_lt (by linarith only [hd,hh y hy β hm r t hr ht])

#print axioms all_strong
#print axioms strong_compact
end ADM.Quantum.Osgood.Quadratic.TwoPoint
