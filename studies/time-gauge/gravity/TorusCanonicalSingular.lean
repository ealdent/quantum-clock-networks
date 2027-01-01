import TorusCanonicalSingularDisjoint
import TorusCanonicalSingularExact

/-! Calibration is singular already at launch. Joint bounded neutral
vacancy tests separate all fixed normal ensembles. -/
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

variable {ι κ : Type*} {Y : ι → ↥neutral} {Z : κ → ↥neutral}
open Singular (mass)

def expectation (Y : ι → ↥neutral) (P : End) :=
  ∑' j, (⟪Y j,P (Y j)⟫_ℂ).re

theorem probe_expectation (Y : ι → ↥neutral) (n : ℕ) :
    expectation Y (probe n).val = mass Y (wedge n) :=
  tsum_congr (fun j => Singular.clear_inner _ (Y j))

theorem calibrated_expectation (Y : ι → ↥neutral) (s c t : ℝ) (n : ℕ) :
    expectation Y ((geometry s c t).action (probe n)).val = calibratedMass s c t Y n := by
  rw [action_probe]
  exact tsum_congr (fun j => witness_inner _ _ _ _ (Y j))

theorem separates (s : ℝ) (hc : c ≠ 0) (τ : ℕ → ℝ)
    (hy : HasSum (fun j => ‖Y j‖^2) 1) (hz : HasSum (fun j => ‖Z j‖^2) 1) :
    Tendsto (fun n => expectation Y (probe n).val -
      expectation Z ((geometry s c (τ n)).action (probe n)).val) atTop (𝓝 1) := by
  simp only [probe_expectation,calibrated_expectation]
  exact maximal_gap s hc τ hy hz

theorem no_normal (s : ℝ) (hc : c ≠ 0) (t : ℝ)
    (hy : HasSum (fun j => ‖Y j‖^2) 1) (hz : HasSum (fun j => ‖Z j‖^2) 1) :
    ¬ ∀ P : ↥instruments, expectation Y P.val =
      expectation Z ((geometry s c t).action P).val := by
  intro he
  have h := separates s hc (fun _ => t) hy hz
  simp only [he,sub_self] at h
  exact one_ne_zero (tendsto_nhds_unique h tendsto_const_nhds)

theorem no_vacuum (s : ℝ) (hc : c ≠ 0) (t : ℝ)
    (hy : HasSum (fun j => ‖Y j‖^2) 1) :
    ¬ ∀ P : ↥instruments, expectation Y P.val =
      (⟪vacuum,((geometry s c t).action P).val vacuum⟫_ℂ).re := by
  intro he
  refine one_pos.not_ge (no_mixed_part s hc (fun _ => t) vacuum hy
    (Eventually.of_forall fun n => le_of_eq ?_))
  rw [← probe_expectation,he,action_probe]

theorem no_vector (s : ℝ) (hc : c ≠ 0) (t : ℝ) (x : ↥neutral) (hx : ‖x‖ = 1) :
    ¬ ∀ P : ↥instruments, (⟪x,P.val x⟫_ℂ).re =
      (⟪vacuum,((geometry s c t).action P).val vacuum⟫_ℂ).re := by
  have hu : HasSum (fun _ : Unit => ‖x‖^2) 1 := by
    simp [hx]
  intro he
  exact no_vacuum s hc t (Y:=fun _ : Unit => x) hu (fun P => by
    simpa only [expectation,tsum_fintype,Fintype.sum_unique] using he P)

#print axioms separates
#print axioms no_normal
#print axioms no_vacuum
#print axioms no_vector
#print axioms exact_vacuum
#print axioms no_global
#print axioms closed_disjoint

end ADM.Quantum.Osgood.Quadratic.Canonical.Escape
