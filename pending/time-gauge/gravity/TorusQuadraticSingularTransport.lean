import TorusQuadraticSingularDense
import TorusQuadraticSingularBlock
import TorusQuadraticHom

/-! The same finite events on the actual limiting local algebra. -/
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


theorem transport_norm_limit (w : Window u a) (ρ : TorusQuantum.Width)
    (hm : Matched s β) {P : End} (hp : Supported S P) (ht : |t| ≤ a) :
    Tendsto (fun h => ‖P (Pair.state β ρ w h t)‖) (𝓝[>] 0)
      (𝓝 ‖transport s c S 0 t P vacuum‖) := by
  simpa only [pull,LinearIsometryEquiv.norm_map,Pair.state] using
    (local_tendsto ρ w hp β hm vacuum ht).norm

theorem transport_empty (w : Window u a) (i : Site) (ht : |t| ≤ a) :
    ‖transport s c {i} 0 t (empty i) vacuum‖^2 = 1 - ‖v (gain s c i) t‖^2 := by
  let ρ : TorusQuantum.Width := ⟨1,one_pos⟩
  have hm : Matched s (Pair.frame s) := fun _ => rfl
  exact tendsto_nhds_unique
    ((transport_norm_limit w ρ hm (empty_supported i) ht).pow 2)
    (single_limit w ρ hm i ht)

theorem transport_no_diagonal (w : Window u a) (ht : |t| ≤ a) (ht₀ : t ≠ 0)
    {p : AllOcc → ℝ} (hn : ∀ μ, 0 ≤ p μ) (hp : HasSum p 1) :
    ¬ ∀ i : Site, ‖transport s c {i} 0 t (empty i) vacuum‖^2 = vacancy {i} p := by
  intro hi
  let ρ : TorusQuantum.Width := ⟨1,one_pos⟩
  have hm : Matched s (Pair.frame s) := fun _ => rfl
  refine no_diagonal (T:=fun _ => t) w ρ hm tendsto_id (abs_pos.mpr ht₀)
    (Eventually.of_forall fun _ => ⟨le_rfl,ht⟩) hn hp fun i => ?_
  rw [← hi]
  exact (transport_norm_limit w ρ hm (empty_supported i) ht).pow 2

theorem transport_vacuum_small (w : Window u a) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t, δ ≤ |t| → |t| ≤ a →
      ‖transport s c (band n) 0 t (clear (band n)) vacuum‖ < ε := by
  let ρ : TorusQuantum.Width := ⟨1,one_pos⟩
  have hm : Matched s (Pair.frame s) := fun _ => rfl
  filter_upwards [band_small w ρ hm hd (half_pos he)] with n hn t hδ ht
  refine lt_of_le_of_lt (le_of_tendsto
    (transport_norm_limit w ρ hm (clear_supported (band n)) ht) ?_) (half_lt_self he)
  exact hn.mono fun _ h => (h t hδ ht).le

/-- Uniform in time away from launch. The finite window follows n
through both the operation and the Heisenberg evolution. -/
theorem transport_small (w : Window u a) (hd : 0 < δ) (x : ↥neutral) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t, δ ≤ |t| → |t| ≤ a →
      ‖transport s c (band n) 0 t (clear (band n)) x‖ < ε := by
  obtain ⟨η,hη,hx⟩ := band_vacates.transfer x he
  filter_upwards [hx,transport_vacuum_small w hd hη] with n hn hv t hδ ht
  exact hn _ (transport_supported w (by simpa using w.pos.le) ht (clear_supported (band n)))
    (by rw [transport_norm,clear_norm]) (hv t hδ ht)

theorem transport_zero (w : Window u a) (ht : |t| ≤ a) (ht₀ : t ≠ 0) (x : ↥neutral) :
    Tendsto (fun n => transport s c (band n) 0 t (clear (band n)) x) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [transport_small w (abs_pos.mpr ht₀) x he] with n hn
  rw [dist_zero_right]
  exact hn t le_rfl ht

/-- The nonlinear propagator itself shares this separation for every
fixed input in the iterated (fixed local experiment first) sense. -/
theorem evolved_small (w : Window u a) (ρ : TorusQuantum.Width) (x : ↥neutral)
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t, δ ≤ |t| → |t| ≤ a →
        ‖clear (band n) (clockU (atPlanck β h) ρ w t x)‖ < ε := by
  filter_upwards [transport_small w hd x (half_pos he)] with n hn
  filter_upwards [local_limit ρ w (clear_supported (band n)) (K:={x}) isCompact_singleton
    (half_pos he)] with h hh β hm t hδ ht
  have h₁ := hh β hm x rfl t ht
  have h₂ := (norm_le_norm_sub_add _ _).trans_lt
    ((add_lt_add h₁ (hn t hδ ht)).trans_eq (add_halves _))
  simpa only [pull,LinearIsometryEquiv.norm_map] using h₂

#print axioms transport_empty
#print axioms transport_no_diagonal
#print axioms transport_small
#print axioms transport_zero
#print axioms evolved_small
end ADM.Quantum.Osgood.Quadratic.Singular
