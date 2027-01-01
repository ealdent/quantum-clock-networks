import DustAllHistories
import DustTowerClock

/-!
# Affine calibration for the full reduced dust space

Pairwise transition probabilities are insensitive to the phases and
nonzero scales chosen to represent the preparations. The parameter
can be calibrated up to an affine transformation if the preparations
cover a whole orbit and the measure has decaying amplitudes.
-/

noncomputable section
namespace ADM.Quantum.Dust
open TorusSpace Wheeler DustEnergy
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 900000

variable (u : Interaction) (Λ : ℝ) {R' : Type*}

theorem lebesgue_readings (a b : ℝ) (hab : a < b) (hb : b < 0)
    {x : (decomposition u Λ).Space (Band.lebesgue a b hab hb)} (hx : x ≠ 0)
    (t : R' → ℝ) (bij : Function.Bijective t) :
    let T := decomposition u Λ
    let L := Band.lebesgue a b hab hb
    (∃ k, Pace.Fits (fun i j => T.gap L x (t i) (t j)) k t) ∧
    ∀ k (s : R' → ℝ), Pace.Fits (fun i j => T.gap L x (t i) (t j)) k s →
      ∃ c d : ℝ, d ≠ 0 ∧ ∀ r, s r = c + d * t r :=
  (decomposition u Λ).relative_time _ (Band.lebesgue_decays a b hab hb) hx t bij

variable {u Λ} {B : Band} {q : R → ℕ → Wave} {p : spatialKernel}

theorem Recovered.calibration (h : Recovered u Λ B q p) (hp : p ≠ 0) (hb : B.Decays)
    (obs : R' → (decomposition u Λ).Space B) (t : R' → ℝ) (bij : Function.Bijective t)
    (ho : ∀ r, ∃ z : ℂ, z ≠ 0 ∧ obs r = z • h.joint.summed B (t r)) :
    (∃ k, Pace.Fits ((decomposition u Λ).readings B obs) k t) ∧
    ∀ k (s : R' → ℝ), Pace.Fits ((decomposition u Λ).readings B obs) k s →
      ∃ c d : ℝ, d ≠ 0 ∧ ∀ r, s r = c + d * t r := by
  have e := (h.strong B _).mpr rfl
  have nz : h.joint.summed B 0 ≠ 0 := by
    rw [e.2]
    exact fun z => hp (h.dynamics.injective (z.trans (map_zero _).symm))
  exact (decomposition u Λ).calibrate B hb e.1 nz obs t bij ho

#print axioms lebesgue_readings
#print axioms Recovered.calibration
end ADM.Quantum.Dust
