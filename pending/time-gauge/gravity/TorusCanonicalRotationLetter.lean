import TorusCanonicalRotationSeat
import TorusQuadraticLetters

/-! Exact Heisenberg phases of the actual supported matrix units,
including inputs with arbitrary spectators. -/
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
open AntiWick.Infinite (momentum)
variable {ν : AllOcc}

theorem energy_join (θ : Site → ℝ) (μ ν : AllOcc) :
    energy θ (μ + ν) = energy θ μ + energy θ ν := by
  simp only [energy,Multiset.map_add,Multiset.sum_add]

theorem full_rotate (ha : Inside A μ) (ν : AllOcc) (θ : Site → ℝ) (x : Space) :
    Letters.full A μ ν (rotate θ x) =
      rotor (energy θ ν - energy θ μ) • rotate θ (Letters.full A μ ν x) := by
  refine lp.ext (funext fun κ => ?_)
  rw [Letters.full_coord ha,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    rotate_apply θ (Letters.full A μ ν x),Letters.full_coord ha]
  split
  · rename_i h
    have hκ := occ_decompose A κ
    rw [h] at hκ
    have hθ : energy θ κ = energy θ μ + energy θ (outsideOcc A κ) :=
      (congrArg (energy θ) hκ.symm).trans (energy_join ..)
    rw [rotate_apply,energy_join,hθ,← mul_assoc,← rotor_add,
      show energy θ ν - energy θ μ + (energy θ μ + energy θ (outsideOcc A κ)) =
        energy θ ν + energy θ (outsideOcc A κ) by ring]
  rw [mul_zero,mul_zero]

theorem letter_rotate (ha : Inside A μ) (hb : Inside A ν) (hμ : momentum μ = 0)
    (hν : momentum ν = 0) (θ : Site → ℝ) {x y : ↥neutral}
    (hy : y.val = rotate θ x.val) :
    (letter ha hb hμ hν y).val =
      rotor (energy θ ν - energy θ μ) • rotate θ (letter ha hb hμ hν x).val := by
  rw [letter_apply,hy,full_rotate ha,letter_apply]

theorem carrier_energy (s c t : ℝ) (J : Reserve E) (R : ℕ) (μ : Multiset WaveMode)
    (hA : sites J R μ ⊆ A) :
    energy (only A (wave s c t)) (occupation J R μ) = total (E R (slots μ)) * elapsed s c t := by
  rw [only_energy _ (occupation_inside J R μ hA),occupation,energy_slots,encoded_slots]

/-- The reserve fee cancels between the two levels of any transition.
This holds on all neutral inputs, with no state normalization. -/
theorem carrier_letter (s c t : ℝ) (J : Reserve E) (R : ℕ)
    (μ ν : Multiset WaveMode) (hμ : sites J R μ ⊆ A) (hν : sites J R ν ⊆ A)
    {x y : ↥neutral} (hy : y.val = rotate (only A (wave s c t)) x.val) :
    let L := letter (occupation_inside J R μ hμ) (occupation_inside J R ν hν)
      (occupation_charge J R μ) (occupation_charge J R ν)
    (L y).val = phase ((Fock.Lift.relative E R (slots μ) - Fock.Lift.relative E R (slots ν)) *
      elapsed s c t) • rotate (only A (wave s c t)) (L x).val := by
  dsimp only
  rw [letter_rotate _ _ _ _ _ hy,carrier_energy s c t J R μ hμ,
    carrier_energy s c t J R ν hν,rotor_phase]
  unfold Fock.Lift.relative
  congr 2
  ring

theorem carrier_replace (J : Reserve E) (R : ℕ) (μ ν : Multiset WaveMode)
    (hμ : sites J R μ ⊆ A) (hν : sites J R ν ⊆ A) :
    letter (occupation_inside J R μ hμ) (occupation_inside J R ν hν)
      (occupation_charge J R μ) (occupation_charge J R ν)
      (J.physical R (Fock.tower (basis WaveMode ν))) =
      J.physical R (Fock.tower (basis WaveMode μ)) := by
  rw [physical_ket,physical_ket,letter_ket]

#print axioms full_rotate
#print axioms letter_rotate
#print axioms carrier_energy
#print axioms carrier_letter
#print axioms carrier_replace
end ADM.Quantum.Osgood.Quadratic.Canonical
