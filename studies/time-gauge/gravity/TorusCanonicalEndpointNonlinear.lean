import TorusCanonicalEndpointTest
import TorusQuadraticTwoPointLocal

/-! A single small-Planck threshold for weak escape of the actual
nonlinear propagators between separated readings. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Endpoint
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open Pair (gain waveAngle)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open Singular (clear quiet vacancy Vacates)
open Pair (left right wedge)
variable {s c t : ℝ} {A S : Finset Site} {i : Site} {μ : AllOcc}
  {x y : Space} {U : Motion} {n : ℕ}

open AntiWick.Infinite (vacuum vacuum_unit)
variable {v : ↥neutral}

open Real (sinh cos sin exp)
open Pair.Escape (high high_injective)
open Action (transferA transferB alpha beta)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
variable {r k a δ : ℝ} {u : Atlas s c}

variable {ε : ℝ} {K : Set ↥neutral}

open TwoPoint (between)
variable {L : Set ↥neutral} {β : ScaleTT.Frame}


abbrev actual (w : Window u a) (ρ : TorusQuantum.Width) (β : ScaleTT.Frame)
    (h r t : ℝ) := between (clockU (atPlanck β h) ρ w) r t

theorem evolved_small (w : Window u a) (ρ : TorusQuantum.Width)
    (hd : 0 < δ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ r t : ℝ, |r| ≤ a → |t| ≤ a → δ ≤ |t-r| →
        ‖clear (band n) (actual w ρ β h r t x)‖ < ε := by
  filter_upwards [compact_small w hd hK (half_pos he)] with n hn
  filter_upwards [TwoPoint.local_limit ρ w (Singular.clear_supported (band n)) hK (half_pos he)]
    with h hh β hm x hx r t hr ht hgap
  have h₁ := hh β hm x hx r t hr ht
  have h₂ := (norm_le_norm_sub_add _ _).trans_lt
    ((add_lt_add h₁ (hn x hx r t hr ht hgap)).trans_eq (add_halves _))
  simpa only [pull,LinearIsometryEquiv.norm_map] using h₂

theorem compact_quiet (hL : IsCompact L) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y ∈ L, ‖y - clear (band n) y‖ < ε := by
  have hε : 0 < ε/3 := by positivity
  obtain ⟨F,_,hf,hcov⟩ := hL.finite_cover_balls hε
  have h₀ := (eventually_all_finite hf).mpr fun y _ =>
    (vacates.strong y).eventually (Metric.ball_mem_nhds y hε)
  filter_upwards [h₀] with n hn y hy
  obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp (hcov hy)
  have h₁ := Metric.mem_ball.mp hyz
  have h₂ := Metric.mem_ball.mp (hn z hz)
  rw [dist_eq_norm] at h₁
  rw [dist_comm,dist_eq_norm] at h₂
  let P := clear (band n)
  have h₃ : ‖P z - P y‖ < ε/3 := by
    rw [norm_sub_rev,←map_sub]
    exact (Pair.Escape.project_le _ _).trans_lt h₁
  have hh : y - P y = y-z + (z-P z) + (P z-P y) := by abel
  change ‖y - P y‖ < ε
  rw [hh]
  exact (norm_add_le _ _).trans_lt ((add_lt_add
    ((norm_add_le _ _).trans_lt (add_lt_add h₁ h₂)) h₃).trans_eq (by ring))

private theorem weak_bound (n : ℕ) (x y : ↥neutral) :
    ‖⟪y,x⟫_ℂ‖ ≤ ‖y-clear (band n) y‖ * ‖x‖ + ‖y‖ * ‖clear (band n) x‖ := by
  have he : ⟪y,x⟫_ℂ = ⟪y-clear (band n) y,x⟫_ℂ + ⟪y,clear (band n) x⟫_ℂ := by
    rw [inner_sub_left,clear,Pair.Escape.project_inner,sub_add_cancel]
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))

private theorem ratio_small {M b y : ℝ} (hb : 0 ≤ b)
    (h : y ≤ M) (hc : b < ε / 2 / (|M|+1)) : b*y < ε/2 := by
  have hv := (lt_div_iff₀ (show 0 < |M|+1 by positivity)).mp hc
  exact (mul_le_mul_of_nonneg_left
    (h.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))) hb).trans_lt hv

/-- The selected band depends only on the tolerance and the two compact
sets of vectors. It is fixed before taking the small-Planck limit. -/
theorem weak (w : Window u a) (ρ : TorusQuantum.Width)
    (hd : 0 < δ) (hK : IsCompact K) (hL : IsCompact L) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ y ∈ L, ∀ r t : ℝ, |r| ≤ a → |t| ≤ a → δ ≤ |t-r| →
        ‖⟪y,actual w ρ β h r t x⟫_ℂ‖ < ε := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨N,hN⟩ := hL.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨n,hn,he'⟩ := ((compact_quiet hL (show 0 < ε/2/(|M|+1) by positivity)).and
    (evolved_small w ρ hd hK (show 0 < ε/2/(|N|+1) by positivity))).exists
  filter_upwards [he'] with h hh β hm x hx y hy r t hr ht hg
  refine (weak_bound n _ _).trans_lt ((add_lt_add ?_ ?_).trans_eq (add_halves ε))
  · rw [LinearIsometryEquiv.norm_map]
    exact ratio_small (norm_nonneg _) (hM x hx) (hn y hy)
  rw [mul_comm]
  exact ratio_small (norm_nonneg _) (hN y hy) (hh β hm x hx r t hr ht hg)

#print axioms evolved_small
#print axioms compact_quiet
#print axioms weak

end ADM.Quantum.Osgood.Quadratic.Canonical.Endpoint
