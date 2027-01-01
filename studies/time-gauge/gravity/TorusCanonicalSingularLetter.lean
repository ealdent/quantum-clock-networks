import TorusCanonicalSingularStrong
import TorusCanonicalObserve

/-! Local physical projections separate the original and calibrated readings.
The active set can be extended without changing any such projection. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Escape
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

theorem inverse (h : Calibrated s c A t U) : Calibrated s (-c) A (-t) U.symm where
  good := h.good.inv
  rows i hi := by
    rw [show 1/gain s (-c) i = -(1/gain s c i) by simp only [gain,div_neg,neg_mul]]
    exact send_inv (h.rows i hi) h.good
  outside j hj := (h.outside j hj).inv h.good

def witness (s c t : ℝ) (n : ℕ) : End :=
  observe (meter_spec s c (wedge n) t).good.restrict (clear (wedge n))

theorem on_active (h : Calibrated s c A t U) (hs : wedge n ⊆ A) :
    witness s c t n = observe h.good.restrict (clear (wedge n)) :=
  (meter_spec s c (wedge n) t).agree h (Singular.clear_supported _) hs

theorem on_inverse (h : Calibrated s c A t U) (hs : wedge n ⊆ A) :
    witness s (-c) (-t) n = observe h.good.restrict.symm (clear (wedge n)) :=
  on_active (inverse h) hs

theorem witness_local (s c t : ℝ) (n : ℕ) :
    Supported (wedge n) (witness s c t n) :=
  (meter_spec s c (wedge n) t).preserves (Singular.clear_supported _)

theorem witness_norm (s c t : ℝ) (n : ℕ) :
    ‖witness s c t n‖ = 1 := (observe_norm _ _).trans (Singular.clear_norm _)

theorem witness_sa (s c t : ℝ) (n : ℕ) : IsSelfAdjoint (witness s c t n) := by
  unfold IsSelfAdjoint witness
  rw [←observe_star,Singular.clear_sa _]

theorem witness_idem (s c t : ℝ) (n : ℕ) :
    witness s c t n * witness s c t n = witness s c t n := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.mul_apply,witness,observe_apply,observe_apply,
    LinearIsometryEquiv.apply_symm_apply,←ContinuousLinearMap.mul_apply,Singular.clear_idem]

theorem witness_inner (s c t : ℝ) (n : ℕ) (x : ↥neutral) :
    (⟪x,witness s c t n x⟫_ℂ).re = ‖witness s c t n x‖^2 := by
  let W := (meter_spec s c (wedge n) t).good.restrict
  change (⟪x,W.symm (clear (wedge n) (W x))⟫_ℂ).re = ‖W.symm (clear (wedge n) (W x))‖^2
  rw [← W.inner_map_map x,W.apply_symm_apply,W.symm.norm_map,Singular.clear_inner]

theorem central {P : End} (hp : Supported A P) (s c : ℝ) :
    ∀ᶠ n in atTop, Commute P (clear (wedge n)) ∧ ∀ t, Commute P (witness s c t n) := by
  filter_upwards [wedge_vacates.avoids A] with n hn
  exact ⟨Singular.clear_commutes hp hn,fun t => separate hp (witness_local s c t n) hn⟩

theorem witness_zero (s : ℝ) (hc : c ≠ 0) (τ : ℕ → ℝ) (x : ↥neutral) :
    Tendsto (fun n => witness s c (τ n) n x) atTop (𝓝 0) :=
  strong hc (fun n => meter_spec s c (wedge n) (τ n))
    (Eventually.of_forall fun _ => Finset.Subset.refl _) x

#print axioms on_inverse
#print axioms witness_local
#print axioms witness_inner
#print axioms central
#print axioms witness_zero

end ADM.Quantum.Osgood.Quadratic.Canonical.Escape
