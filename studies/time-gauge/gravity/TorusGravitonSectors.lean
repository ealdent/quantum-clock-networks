import TorusGravitonStrong
import TorusGravitonCentral

/-! # The locality boundary applies to the exact nonlinear evolution -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open Fluct (Family)
open AntiWick.Infinite (Space)
variable {k T : ℝ} {i : Site} {R : Family}

open AntiWick.Infinite (End)
open Sample (ev ev_eq ev_real Hilbert)
variable {N : ℕ} {x : Hilbert} {y ε : ℝ}

open AntiWick.Infinite (vacuum_unit)
variable {n l : ℕ} {h C D : ℝ} {ψ : ℝ → Hilbert}

open TorusAtlas.Clip.Boundary (particles)
variable {h₀ : ℝ} {X : ℝ → ℝ → Hilbert}

open Sample (raw resolution resolution_pos)
variable {δ η b : ℝ} {K L : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}

open Central (Incoherent)
variable {s' d : ℝ} {v' : Atlas s' d} {w' : Window v' b} {σ : TorusQuantum.Width}
  {γ : ScaleTT.Frame} {y' : Hilbert}

theorem finite_pair (w : Window u a) (w' : Window v' b)
    (ρ σ : TorusQuantum.Width) (hm : Matched s β) (hm' : Matched s' γ)
    (hx : x ∈ particles) (hux : ‖x‖ = 1) (hy : y' ∈ particles) (huy : ‖y'‖ = 1)
    (ht : |t| ≤ a) (hr : |r| ≤ b)
    (hne : t ≠ r ∨ (t ≠ 0 ∧ launchRate s c ≠ launchRate s' d)) :
    Incoherent (𝓝[>] 0) (fun h => run β ρ w x h t) (fun h => run γ σ w' y' h r) := by
  have hX := fun h => (run_norm β ρ w x h t).trans hux
  have hY := fun h => (run_norm γ σ w' y' h r).trans huy
  by_cases h : t = r
  · subst r
    obtain ⟨ht0,hn⟩ := hne.resolve_left (not_not.mpr rfl)
    refine Central.rate_off level_limit (.of_forall hX) (.of_forall hY) u.branch v'.branch
      ht0 hn ?_ ?_
    · refine Metric.tendsto_nhds.mpr fun ε he => ?_
      filter_upwards [finite_accurate w ρ hx hux he] with l hh
      rw [dist_zero_right,Real.norm_eq_abs,abs_norm]
      exact (hh β hm t ht).2
    · refine Metric.tendsto_nhds.mpr fun ε he => ?_
      filter_upwards [finite_accurate w' σ hy huy he] with l hh
      rw [dist_zero_right,Real.norm_eq_abs,abs_norm]
      exact (hh γ hm' t hr).2
  · refine Central.time_off level_limit (.of_forall hX) (.of_forall hY) h ?_ ?_
    · refine Metric.tendsto_nhds.mpr fun ε he => ?_
      filter_upwards [finite_accurate w ρ hx hux he] with l hh
      rw [dist_zero_right,Real.norm_eq_abs,abs_norm]
      exact (hh β hm t ht).1
    · refine Metric.tendsto_nhds.mpr fun ε he => ?_
      filter_upwards [finite_accurate w' σ hy huy he] with l hh
      rw [dist_zero_right,Real.norm_eq_abs,abs_norm]
      exact (hh γ hm' r hr).1

theorem extend_left (w : Window u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    {Y : ℝ → Hilbert} (hY : ∀ h, ‖Y h‖ = 1) (hu : ‖x‖ = 1)
    (hm : ∀ z ∈ particles, ‖z‖ = 1 →
      Incoherent (𝓝[>] 0) (fun h => run β ρ w z h t) Y) :
    Incoherent (𝓝[>] 0) (fun h => run β ρ w x h t) Y := by
  intro A hA
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨z,hz,huz,hd⟩ := nearby hu (show 0 < ε/2/(‖A‖+1) by positivity)
  rw [lt_div_iff₀ (by positivity : 0 < ‖A‖+1)] at hd
  filter_upwards [Metric.tendsto_nhds.mp (hm z hz huz A hA) _ (half_pos he)] with h hh
  rw [dist_zero_right] at hh ⊢
  have hb := Central.matrix_bound A (run β ρ w x h t-run β ρ w z h t) (Y h)
  rw [inner_sub_left,run_diff,hY,mul_one] at hb
  refine (norm_le_norm_sub_add _ ⟪run β ρ w z h t,A (Y h)⟫_ℂ).trans_lt ?_
  linarith only [hb,hh,hd,norm_nonneg (x-z)]

theorem pair_off (w : Window u a) (w' : Window v' b)
    (ρ σ : TorusQuantum.Width) (hm : Matched s β) (hm' : Matched s' γ)
    (hux : ‖x‖ = 1) (huy : ‖y'‖ = 1) (ht : |t| ≤ a) (hr : |r| ≤ b)
    (hne : t ≠ r ∨ (t ≠ 0 ∧ launchRate s c ≠ launchRate s' d)) :
    Incoherent (𝓝[>] 0) (fun h => run β ρ w x h t) (fun h => run γ σ w' y' h r) := by
  refine extend_left w β ρ (fun h => (run_norm γ σ w' y' h r).trans huy) hux ?_
  intro z hz huz
  apply Incoherent.symm
  refine extend_left w' γ σ (fun h => (run_norm β ρ w z h t).trans huz) huy ?_
  intro v hv huv
  exact (finite_pair w w' ρ σ hm hm' hz huz hv huv ht hr hne).symm

#print axioms finite_pair
#print axioms extend_left
#print axioms pair_off

end ADM.Quantum.Osgood.Pair
