import TorusCanonicalEndpointTest

/-! Every pair of distinct endpoint times gives a disjoint representation
of the completed physical observable algebra. -/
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

variable {p q : Reading a} {R : End}

/-- The whole intertwining defect remains in the strong limit. -/
theorem defect (w : Window u a) (hne : p ≠ q) (R : End) (x : ↥neutral) :
    Tendsto (fun n => (R * (probe n).val - (closedDynamics w p q (probe n)).val * R) x)
      atTop (𝓝 (R x)) := by
  have h := (R.continuous.tendsto x).comp (vacates.strong x)
  simpa only [sub_zero] using h.sub (strong w hne (R x))

theorem price (w : Window u a) (hne : p ≠ q) (he : 0 ≤ ε)
    (h : ∀ᶠ n in atTop,
      ‖R * (probe n).val - (closedDynamics w p q (probe n)).val * R‖ ≤ ε) :
    ‖R‖ ≤ ε := by
  refine R.opNorm_le_bound he (fun x => le_of_tendsto (defect w hne R x).norm ?_)
  filter_upwards [h] with n hn
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

theorem closed_price (w : Window u a) (hne : p ≠ q) (he : 0 ≤ ε)
    (h : ∀ P : ↥completed, ‖P‖ ≤ 1 → ‖R * P.val - (closedDynamics w p q P).val * R‖ ≤ ε) :
    ‖R‖ ≤ ε :=
  price w hne he (Eventually.of_forall fun n => h (probe n) (probe_norm n).le)

theorem probe_disjoint (w : Window u a) (hne : p ≠ q)
    (h : ∀ᶠ n in atTop, R * (probe n).val = (closedDynamics w p q (probe n)).val * R) :
    R = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  refine tendsto_nhds_unique ((defect w hne R x).congr' ?_) tendsto_const_nhds
  filter_upwards [h] with n hn
  rw [hn,sub_self]

/-- R may be any bounded operator on the charge-zero Hilbert space. -/
theorem disjoint (w : Window u a) (hne : p ≠ q)
    (h : ∀ P : ↥completed, R * P.val = (closedDynamics w p q P).val * R) : R = 0 :=
  probe_disjoint w hne (Eventually.of_forall fun n => h (probe n))

theorem disjoint_reverse (w : Window u a) (hne : p ≠ q)
    (h : ∀ P : ↥completed, R * (closedDynamics w p q P).val = P.val * R) : R = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hz := (R.continuous.tendsto _).comp (strong w hne x)
  rw [map_zero] at hz
  refine tendsto_nhds_unique ((vacates.strong (R x)).congr' ?_) hz
  exact Eventually.of_forall fun n => (DFunLike.congr_fun (h (probe n)) x).symm

theorem no_unitary (w : Window u a) (hne : p ≠ q) (W : Physical) :
    ¬ ∀ P : ↥completed, (closedDynamics w p q P).val = observe W P.val := by
  intro h
  have he := disjoint_reverse w hne
    (R:=W.toContinuousLinearEquiv.toContinuousLinearMap) (fun P => by
      rw [h]
      refine ContinuousLinearMap.ext fun x => ?_
      change W (W.symm (P.val (W x))) = P.val (W x)
      exact W.apply_symm_apply _)
  have hz : W vacuum = 0 := DFunLike.congr_fun he vacuum
  have hu := W.norm_map vacuum
  rw [hz,norm_zero,vacuum_unit] at hu
  exact zero_ne_one hu

#print axioms defect
#print axioms closed_price
#print axioms disjoint
#print axioms disjoint_reverse
#print axioms no_unitary

end ADM.Quantum.Osgood.Quadratic.Canonical.Endpoint
