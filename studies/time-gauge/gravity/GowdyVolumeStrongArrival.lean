import GowdyVolumeStrongTracks
import GowdyVolumeCrossing
import GowdyVolumeConcentrationCalibration

/-! # Inverse calibration governs the quantum crossing distribution -/
noncomputable section
namespace ADM.Gowdy.VolumeStrong
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set VolumeProp VolumePhase VolumeChannel
open Weyl (phase)
open scoped InnerProductSpace
variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
variable {A : ∀ n, Model (E n)} {v : ∀ n, E n} {s : ℕ → ℝ} {d : ℝ → ℝ} {I : Set ℝ}

open History MeasureTheory VolumeFlow VolumeCrossing
open ArealFourier (tensor)
open ArealWindow (law)
open VolumeConcentration (Calibration travel calibrate)

theorem calibrated (hu : TendstoLocallyUniformly (fun n => action (A n) (v n) (s n))
    d atTop) : Calibration (travel d) := by
  have hm (n) : Monotone (action (A n) (v n) (s n)) := by
    apply monotone_of_deriv_nonneg (fun b => (action_deriv _ _ _ b).differentiableAt)
    intro b
    rw [(action_deriv _ _ _ b).deriv]
    exact μ_nonneg _ _ _ _
  apply calibrate (hu.continuous (Eventually.of_forall fun _ => action_continuous _ _ _))
  intro a b hab
  exact le_of_tendsto_of_tendsto
    (hu.tendstoLocallyUniformlyOn.tendsto_at (mem_univ a))
    (hu.tendstoLocallyUniformlyOn.tendsto_at (mem_univ b))
    (Eventually.of_forall fun n => hm n hab)

def arrival (d : ℝ → ℝ) (c q : ℝ) := Function.invFun (travel d) (c-q)

theorem arrival_lt (hc : Calibration (travel d)) (b c : ℝ) :
    arrival d c ⁻¹' Iio b = (fun q => q + (d b + 3/4*b)) ⁻¹' Ioi c := by
  ext q
  simp only [mem_preimage,mem_Iio,mem_Ioi,arrival]
  rw [← hc.strict.lt_iff_lt,hc.read,travel]
  constructor <;> intro h <;> linarith

theorem crossings (ht : TracksOn A v s d I) (hv : ∀ n, ‖v n‖ = 1)
    (hc : Calibration (travel d)) (f : Weyl.H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b ∈ I, ∀ c : ℝ,
      |((crossing (A n) c).μ (shift (s n) (tensor f (v n))) (Iio b)).toReal -
        (law (Weyl.fourier f) (arrival d c ⁻¹' Iio b)).toReal| < ε := by
  filter_upwards [ht.uniform_law hv f hε] with n hn b hb c
  rw [VolumeSpectral.Family.μ_Iio,← VolumeSpectral.Family.μ_Iic,
    crossed_by,arrival_lt hc]
  exact hn b hb _ measurableSet_Ioi

#print axioms calibrated
#print axioms arrival
#print axioms arrival_lt
#print axioms crossings

end ADM.Gowdy.VolumeStrong
