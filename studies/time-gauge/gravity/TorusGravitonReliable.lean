import TorusGravitonObserve

/-! # Joint measurement on any norm-compact set of initial states -/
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

variable {B : Set Hilbert}

def Reliable (w : Window u a) (ρ : TorusQuantum.Width) (h η δ : ℝ) (x : Hilbert) : Prop :=
  ∀ β : ScaleTT.Frame, Matched s β → ∀ t : ℝ, |t| ≤ a →
    ∀ S, Reject s c h t η S → ev (run β ρ w x h t) (effect h S) < δ

theorem reliable_near {x y : Hilbert} (hy : Reliable w ρ h η (δ/4) y)
    (hd : ‖x-y‖ < Real.sqrt (δ/4)) : Reliable w ρ h η δ x := by
  intro β hm t ht S hs
  have he := ev_near _ (effect_range h S) (run β ρ w x h t) (run β ρ w y h t)
  rw [run_diff] at he
  have he' := (Real.lt_sqrt (norm_nonneg _)).mp hd
  linarith only [he,he',hy β hm t ht S hs]

theorem reliable (w : Window u a) (ρ : TorusQuantum.Width)
    (hu : ‖x‖ = 1) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Reliable w ρ h η δ x := by
  obtain ⟨y,hy,hyu,hd⟩ := nearby hu (show 0 < Real.sqrt (δ/4) by positivity)
  filter_upwards [finite_joint w ρ hy hyu,
    (jointCost_zero s c η).eventually (gt_mem_nhds (show 0 < δ/4 by positivity))]
    with h hh he
  exact reliable_near (fun β hm t ht S hs => (hh β hm t ht η hη S hs).trans_lt he) hd

theorem compact_joint (w : Window u a) (ρ : TorusQuantum.Width)
    (hB : IsCompact B) (hu : ∀ x ∈ B, ‖x‖ = 1) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ B, Reliable w ρ h η δ x := by
  obtain ⟨R,hsub,hR,hcov⟩ := hB.finite_cover_balls (show 0 < Real.sqrt (δ/4) by positivity)
  have hy := (eventually_all_finite hR).mpr (fun y hy =>
    reliable w ρ (hu y (hsub hy)) hη (show 0 < δ/4 by positivity))
  filter_upwards [hy] with h hh x hx
  obtain ⟨y,hyr,hd⟩ := mem_iUnion₂.mp (hcov hx)
  rw [Metric.mem_ball,dist_eq_norm] at hd
  exact reliable_near (hh y hyr) hd

#print axioms reliable_near
#print axioms reliable
#print axioms compact_joint

end ADM.Quantum.Osgood.Pair
