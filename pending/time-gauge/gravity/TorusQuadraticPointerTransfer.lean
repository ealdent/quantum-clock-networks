import TorusQuadraticPointerSignal
import TorusQuadraticTwoPoint

/-! # The fixed detector under the nonlinear neutral evolution -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Pointer
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (End neutral vacuum vacuum_unit)
open Pair.Sample (signal)
open Sequence (origin)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c r t ε δ : ℝ} {u : Atlas s c} {A : Finset Site}
  {K : Set ↥neutral} {n : ℕ}


open TwoPoint (between)
variable (ρ : TorusQuantum.Width) (w : Window u a)

/-- For each fixed resolution the nonlinear action converges at both
endpoints, on arbitrary compact sets of input vectors. -/
theorem transfer (n : ℕ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ r t : Reading a,
      ‖pull (between (clockU (atPlanck β h) ρ w) r) (read n).val t t x -
        (dynamics w r t (read n)).val x‖ < ε := by
  filter_upwards [TwoPoint.local_limit ρ w (supported n).1 hK he] with h hh β hm x hx r t
  rw [dynamics_apply w r t (read n) (supported n).1]
  exact hh β hm x hx r t r.property t.property

theorem between_zero (β : ScaleTT.Frame) :
    between (clockU β ρ w) (origin w) = clockU β ρ w := by
  funext t
  apply LinearIsometryEquiv.ext
  intro x
  rw [TwoPoint.between_apply]
  have hz : (clockU β ρ w (origin w)).symm x = x := by
    change (clockU β ρ w 0).symm x = x
    rw [clockU,add_zero,TorusUnitary.Path.evolve_symm,TorusUnitary.Path.evolve_self]
  rw [hz]

/-- First fix a sufficiently large finite resolution, then take h small.
Every matched frame and all times use this same detector. -/
theorem actual_uniform (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x ∈ K, ∀ t : Reading a,
      let y := clockU (atPlanck β h) ρ w t x
      ‖(read n).val y - (signal t.val:ℂ) • y‖ < ε := by
  filter_upwards [read_uniform w hK (half_pos he)] with n hn
  filter_upwards [transfer ρ w n hK (half_pos he)] with h hh β hm x hx t
  have h₁ := hh β hm x hx (origin w) t
  rw [between_zero] at h₁
  have h₂ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add h₁ (hn x hx t)).trans_eq (add_halves _))
  rw [pull_dist,map_smul,dist_eq_norm] at h₂
  exact h₂

/-- The readout estimate survives any scalar phase, even one chosen after
the launch and readout parameters are set. -/
theorem phase_uniform (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x ∈ K, ∀ t : Reading a, ∀ z : ℂ, ‖z‖ = 1 →
      let y := z • clockU (atPlanck β h) ρ w t x
      ‖(read n).val y - (signal t.val:ℂ) • y‖ < ε := by
  filter_upwards [actual_uniform ρ w hK he] with n hn
  filter_upwards [hn] with h hh β hm x hx t z hz
  dsimp only
  rw [map_smul,smul_comm (signal t.val:ℂ) z,← smul_sub,norm_smul,hz,one_mul]
  exact hh β hm x hx t

#print axioms transfer
#print axioms between_zero
#print axioms actual_uniform
#print axioms phase_uniform
end ADM.Quantum.Osgood.Quadratic.Pointer
