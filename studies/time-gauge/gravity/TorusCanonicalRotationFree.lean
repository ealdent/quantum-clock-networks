import TorusCanonicalRotation
import SliceWeylLiftFlow

/-! The physical free rotation is the radiative Weyl flow in conformal time.
The orientation of a wavevector affects its momentum but not its frequency. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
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

variable {i : Site} {j : AllMode} {μ : AllOcc} {x : Space} {θ φ : Site → ℝ}
  {s c t : ℝ} {A : Finset Site}
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (toAmbient incl slots allSlots WaveMode total)
open ADM.Slice.Tidal.Fock.Lift (Scheme Reserve dynamics)
open ADM.Slice.WaveSharp (phase phase_norm phase_add)
variable {E : Scheme}

theorem rotor_phase (r : ℝ) : rotor r = phase (-r) := by
  rw [rotor,phase,Complex.ofReal_neg,neg_mul,neg_mul,mul_comm]

theorem energy_slots (s c t : ℝ) (μ : Multiset WaveMode) :
    energy (wave s c t) (allSlots μ) = total (slots μ) * elapsed s c t := by
  rw [Fock.slots_total]
  induction μ using Multiset.induction_on with
  | empty => simp [energy,allSlots]
  | cons i μ ih =>
    rw [show allSlots (i ::ₘ μ) = (.inr i : AllMode) ::ₘ allSlots μ by
      simp only [allSlots,Multiset.map_cons],energy_cons,ih,
      Multiset.map_cons,Multiset.sum_cons,add_mul]
    exact congrArg (fun r => r + _) (wave_eq s c t i.1)

/-- No support condition or finiteness is needed for this identity. -/
theorem rotate_wave (s c t : ℝ) (x : Fock.Space) :
    rotate (wave s c t) (toAmbient x) = toAmbient (Fock.flow (elapsed s c t) x) := by
  refine lp.ext (funext fun μ => ?_)
  rw [rotate_apply]
  by_cases hm : μ ∈ Set.range allSlots
  · obtain ⟨ν,rfl⟩ := hm
    rw [Fock.ambient_coeff,Fock.ambient_coeff,Fock.flow_apply,
      Fock.evolution_coeff,energy_slots,rotor_phase]
  have hz (y : Fock.Space) : toAmbient y μ = 0 :=
    Fock.wavesOnly_zero (Fock.tower.symm y) hm
  rw [hz,hz,mul_zero]

theorem tower_ket (μ : Multiset WaveMode) :
    toAmbient (Fock.tower (basis WaveMode μ)) = basis AllMode (allSlots μ) := by
  change Fock.wavesOnly (Fock.tower.symm _) = _
  rw [Fock.tower.symm_apply_apply,Fock.wavesOnly_basis]

theorem rotate_wave_basis (s c t : ℝ) (μ : Multiset WaveMode)
    (hμ : Inside A (allSlots μ)) :
    rotate (only A (wave s c t)) (basis AllMode (allSlots μ)) =
      phase (-(total (slots μ) * elapsed s c t)) • basis AllMode (allSlots μ) := by
  rw [only_basis _ hμ,rotate_basis,energy_slots,rotor_phase]

theorem rotate_wave_ket (s c t : ℝ) (μ : Multiset WaveMode)
    (hμ : Inside A (allSlots μ)) :
    rotate (only A (wave s c t)) (basis AllMode (allSlots μ)) =
      toAmbient (Fock.flow (elapsed s c t) (Fock.tower (basis WaveMode μ))) := by
  rw [only_basis _ hμ,← rotate_wave,tower_ket]

theorem rotate_physical (s c t : ℝ) (J : Reserve E) (R : ℕ) (x : Fock.Space) :
    phase (E.fee R * elapsed s c t) • rotate (wave s c t) (J.physical R x).val =
      (J.physical R (dynamics E R (elapsed s c t) x)).val := by
  rw [J.physical_flow,J.physical_val,rotate_wave]

theorem only_physical (s c t : ℝ) (J : Reserve E) (R : ℕ) (x : Fock.Space)
    (h : ∀ μ, (J.physical R x).val μ ≠ 0 → Inside A μ) :
    phase (E.fee R * elapsed s c t) • rotate (only A (wave s c t)) (J.physical R x).val =
      (J.physical R (dynamics E R (elapsed s c t) x)).val := by
  rw [only_apply _ h,rotate_physical]

#print axioms energy_slots
#print axioms rotate_wave
#print axioms rotate_wave_basis
#print axioms rotate_wave_ket
#print axioms rotate_physical
#print axioms only_physical
end ADM.Quantum.Osgood.Quadratic.Canonical
