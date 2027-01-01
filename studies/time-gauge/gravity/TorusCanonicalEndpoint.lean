import TorusCanonicalEndpointDisjoint
import TorusCanonicalEndpointNonlinear

/-! Endpoint disjointness and uniform nonlinear escape on compact sets. -/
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


variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem compact_zero (w : Window u a) (ρ : TorusQuantum.Width)
    (A : ↥neutral →L[ℂ] F) (hA : IsCompactOperator A)
    (hd : 0 < δ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ r t : ℝ, |r| ≤ a → |t| ≤ a → δ ≤ |t-r| →
        ‖A (actual w ρ β h r t x)‖ < ε := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨D,hD,hAD⟩ := hA.image_closedBall_subset_compact M
  filter_upwards [weak w ρ hd hK (hD.image A.adjoint.continuous) (sq_pos_of_pos he)] with
    h hh β hm x hx r t hr ht hg
  let y := actual w ρ β h r t x
  have hy : A y ∈ D := hAD (mem_image_of_mem A (by
    rw [Metric.mem_closedBall,dist_zero_right,show ‖y‖ = ‖x‖ from LinearIsometryEquiv.norm_map _ _]
    exact hM x hx))
  have hsq : ‖⟪A.adjoint (A y),y⟫_ℂ‖ < ε^2 :=
    hh β hm x hx _ (mem_image_of_mem _ hy) r t hr ht hg
  rw [ContinuousLinearMap.adjoint_inner_left] at hsq
  have hb := ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans_lt hsq
  rw [show (⟪A y,A y⟫_ℂ).re = ‖A y‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _] at hb
  exact lt_of_pow_lt_pow_left₀ 2 he.le hb

/-- No choice of scalar phase can yield norm convergence to a fixed output
for nonzero input. The squared distance approaches the sum of squared norms
uniformly, even for compact input and target sets. -/
theorem separation (w : Window u a) (ρ : TorusQuantum.Width)
    (hd : 0 < δ) (hK : IsCompact K) (hL : IsCompact L) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ y ∈ L, ∀ r t : ℝ, |r| ≤ a → |t| ≤ a → δ ≤ |t-r| →
      ∀ z : ℂ, ‖z‖ = 1 →
        |‖y - z • actual w ρ β h r t x‖^2 - (‖y‖^2 + ‖x‖^2)| < ε := by
  filter_upwards [weak w ρ hd hK hL (half_pos he)] with h hh β hm x hx y hy r t hr ht hg z hz
  have h₁ := hh β hm x hx y hy r t hr ht hg
  let v := actual w ρ β h r t x
  have h₂ : |(⟪y,z • v⟫_ℂ).re| < ε/2 := by
    refine (Complex.abs_re_le_norm _).trans_lt ?_
    rw [inner_smul_right,norm_mul,hz,one_mul]
    exact h₁
  change |‖y - z • v‖^2 - (‖y‖^2 + ‖x‖^2)| < ε
  rw [norm_sub_sq (𝕜:=ℂ),norm_smul,hz,one_mul,show ‖v‖ = ‖x‖ from LinearIsometryEquiv.norm_map _ _]
  change |RCLike.re ⟪y,z • v⟫_ℂ| < ε/2 at h₂
  exact abs_lt.mpr (by constructor <;> linarith only [(abs_lt.mp h₂).1,(abs_lt.mp h₂).2])

#print axioms transfer_re
#print axioms exact_product
#print axioms disjoint
#print axioms no_unitary
#print axioms weak
#print axioms compact_zero
#print axioms separation

end ADM.Quantum.Osgood.Quadratic.Canonical.Endpoint
