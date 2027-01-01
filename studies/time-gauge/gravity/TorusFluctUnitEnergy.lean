import TorusFluctUnitRate
import TorusFluctGrowth

/-! # The exact clipped Hamiltonian gives the reduced shear hierarchy -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open AntiWick.Infinite (vacuum_unit law analyze diagonal diagonal_integrable resolution_sq)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Noise (meter meter_value spectator spectator_update spectator_nonnegative spectator_le
  shear_expansion energy erase times times_mean)

variable {s c A T t B C : ℝ} {u : Atlas s c} {window : Window u A}
  {j : Fin 5} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open Noise (linearPrice loadEnergy)

theorem shear_gain_ne_zero (hc : c ≠ 0) (s : ℝ) (ρ : TorusQuantum.Width) :
    linearPrice c s ρ ≠ 0 := by
  have hp : 0 < ρ.val := ρ.property
  unfold linearPrice
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num) hc) (Real.exp_pos _).ne')
    (pow_ne_zero _ hp.ne')

theorem shear_gain_shift (s c t : ℝ) (ρ : TorusQuantum.Width) :
    lambda (linearPrice c s ρ) t = (-4/c) * Real.exp (-(3*(s+t))) * ρ.val^2 := by
  rw [lambda,linearPrice,show -(3*(s+t)) = -(3*s) + -(3*t) by ring,Real.exp_add]
  ring

variable {frame : ℝ → ScaleTT.Frame}

/-- The Taylor coefficient and spectator probe now come from the exact clock
symbol. A uniform mean energy bound is the only input about the evolved state. -/
theorem vacuumEntries_of_load (j : Fin 5) (hT : T ≤ A)
    (hh : Tendsto (fun h => (frame h).hbar) (𝓝[>] (0:ℝ)) (𝓝 0))
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      loadEnergy (frame h) ρ window vacuum t ≤ B * (frame h).hbar ^ ((9:ℝ)/10)) :
    Approx (linearPrice c s ρ) T (vacuumEntries j frame ρ window) := by
  obtain ⟨C,hC,hf⟩ := shear_expansion window ρ j
  refine vacuumEntries_approx (G:=fun h => unitMeterCost C (frame h) ρ window j)
    (k:=4) ?_ (unitMeterCost_small j hC hh he)
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with h hu t ht
  have hm : (frame h).unit ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact hu.le) zero_le_one
  refine ⟨unitMeterCost_nonneg hC,unitMeterCost_update,?_⟩
  intro z
  rw [shear_gain_shift]
  refine (hf (frame h) hm t (ht.trans hT) z).trans ?_
  rw [unitMeterCost_value,mul_assoc C]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (shear_price_bound (frame h).positive (spectator_nonnegative (frame h) ρ window j t z)) hC)
    (by positivity)

/-- At Planck parameter h the same statement uses h directly in the load bound. -/
theorem vacuumEntries_atPlanck (j : Fin 5) (hT : T ≤ A)
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      loadEnergy (atPlanck β h) ρ window vacuum t ≤ B * h ^ ((9:ℝ)/10)) :
    Approx (linearPrice c s ρ) T (vacuumEntries j (atPlanck β) ρ window) := by
  refine vacuumEntries_of_load (B:=B) j hT (atPlanck_limit β) ?_
  filter_upwards [he,self_mem_nhdsWithin] with h hE hh t ht
  have eh : (atPlanck β h).hbar = h := by
    rw [atPlanck_pos β (show 0 < h from hh),AntiWick.Infinite.Packet.Chart.quantum_hbar]
  rw [eh]
  exact hE t ht

/-- The self-adjoint, norm-one-half readout on the physical space separates
all pairs of times for sufficiently small h on one fixed interval. -/
theorem shearClock_of_load (j : Fin 5) (ht : 0 < T) (hT : T ≤ A)
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      loadEnergy (atPlanck β h) ρ window vacuum t ≤ B * h ^ ((9:ℝ)/10)) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t₁ t₂ : ℝ,
      |t₁| ≤ τ → |t₂| ≤ τ →
      |linearPrice c s ρ| * b 0 / 2 * |t₂ - t₁| ≤
      |expect (shearReadout j) (clockU (atPlanck β h) ρ window t₂ vacuum) -
        expect (shearReadout j) (clockU (atPlanck β h) ρ window t₁ vacuum)| :=
  shearReadout_separation (vacuumEntries_atPlanck j hT he) (shear_gain_ne_zero u.branch s ρ) ht

#print axioms shear_gain_ne_zero
#print axioms shear_gain_shift
#print axioms vacuumEntries_of_load
#print axioms vacuumEntries_atPlanck
#print axioms shearClock_of_load

end ADM.Quantum.Osgood.Fluct
