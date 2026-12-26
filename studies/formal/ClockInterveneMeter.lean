import Formal.ClockInterveneErase
import Formal.ClockInterveneSector

/-! Where did the noncommuting operation come from? A sharp Z read of
the internal clock cannot be supplied by an initially independent
stationary meter and a test commuting with the total Hamiltonian.
Two normalized clock calibration states already force worst error ≥ 1/2. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Complex Finset
open scoped ComplexConjugate

def sample (b : Bool) := halfRoot • (ground + sign b • spot K)

theorem sample_size (b : Bool) : StillGround.mass (sample b) = 1 := by
  rw [sample,scale_mass,half_norm,spot,masses ground_energy
    (scaled_one (dial_energy ground_energy hands.1) _),scale_mass,dial_mass,
    ground_mass,signs]
  norm_num

theorem sample_bit (b : Bool) (x : Bits) (h : x K ≠ b) : sample b x = 0 := by
  simp only [sample,spot,dial,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  cases u : x K <;> cases b <;> simp [u,sign] at h ⊢

abbrev Test := Vector →ₗ[ℂ] Vector

def Conserved (F : Test) := ∀ f, device (F f) = F (device f)

theorem equal_calibration {F : Test} (h : Conserved F) :
    bracket (sample false) (F (sample false)) = bracket (sample true) (F (sample true)) := by
  have g : device (F ground) = 0 := by rw [h,ground_energy,map_zero]
  have f : device (F (spot K)) = F (spot K) := by
    rw [h,spot,dial_energy ground_energy hands.1]
  have x := orthogonal_energies ground_energy f
  have y : bracket (spot K) (F ground) = 0 := by
    rw [spot,← cross,orthogonal_energies g (dial_energy ground_energy hands.1),map_zero]
  have z (u v : Vector) (a : ℂ) : bracket (a • u) v = conj a * bracket u v := by
    rw [← cross, bracket_scalar,map_mul,cross]
  simp only [sample,map_smul,map_add,bracket_scalar,z,bracket_sum,x,y,sign_real]
  simp [sign]

variable {Y : Type} [Fintype Y]

/-- In the energy basis of the independent meter, the block equation
for [H ⊗ I + I ⊗ E, F] = 0. No restriction on degeneracies. -/
def JointTest (E : Y → ℝ) (F : Y → Y → Test) :=
  ∀ i j f, device (F i j f) + (E i : ℂ) • F i j f =
    F i j (device f) + (E j : ℂ) • F i j f

/-- Tr((|x⟩⟨x| ⊗ σ) F) with a fixed meter state σ. -/
def meterRate (σ : Sector.Table Y) (F : Y → Y → Test) (x : Vector) :=
  (∑ i, ∑ j, σ i j * bracket x (F j i x)).re

theorem meter_blind {E : Y → ℝ} {σ : Sector.Table Y} {F : Y → Y → Test}
    (s : Sector.Invariant E σ) (h : JointTest E F) :
    meterRate σ F (sample false) = meterRate σ F (sample true) := by
  unfold meterRate
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : E i = E j
  · have t : Conserved (F j i) := by
      intro f
      have u := h j i f
      rw [e] at u
      exact add_right_cancel u
    rw [equal_calibration t]
  rw [s i j e,zero_mul,zero_mul]

/-- A fixed coin is already minimax for this pair of calibrations. -/
theorem calibration_floor {E : Y → ℝ} {σ : Sector.Table Y} {F : Y → Y → Test}
    (s : Sector.Invariant E σ) (h : JointTest E F) {ε : ℝ}
    (a : |meterRate σ F (sample false)| ≤ ε)
    (b : |meterRate σ F (sample true) - 1| ≤ ε) : 1/2 ≤ ε := by
  rw [← meter_blind s h] at b
  linarith [(abs_le.mp a).2,(abs_le.mp b).1]

end ClockNetwork.Intervene.Relay
