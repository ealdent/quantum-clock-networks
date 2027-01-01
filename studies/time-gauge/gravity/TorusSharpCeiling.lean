import TorusSharpCalibration
import TorusChargeCost

/-! # Any uniform particle cap removes the excess -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

open AntiWick.Infinite.Packet (Localized Initialized)
open Motion.Moving (Corresponds)
open Osgood (UniformZero Propagates)
variable {ψ : ℝ → ↥neutral} {γ : ℝ → Input} {F : ℝ → Detector}

open MeasureTheory
open AntiWick.Infinite (AllMode AllOcc law analyze diagonal_integrable)
open AntiWick.Infinite.Packet (husimi scaled scaled_measurable scaled_bound)
variable {α : Labels}

open AntiWick.Infinite.Packet (power)
open AntiWick.Infinite.Packet.Charge (occupationLaw eventually_probability)
open AntiWick.Infinite.Packet.Cost (L1At expectation)
open AntiWick.Infinite.Occupation (fock_mass)
variable {M : ℝ}

def Ceiling (M : ℝ) (ψ : ℝ → ↥neutral) :=
  ∀ h > 0, ∀ μ, (ψ h).val μ ≠ 0 → (μ.card:ℝ) * h ≤ M

theorem Ceiling.le (hc : Ceiling M ψ) (hh : 0 < h) (i : Fin 5) (μ : AllOcc)
    (hn : (ψ h).val μ ≠ 0) : h * (μ.count (mode i) : ℝ) ≤ M := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Multiset.count_le_card _ _))
    hh.le).trans (hc h hh μ hn)

theorem Ceiling.finite (hc : Ceiling M ψ) : NumberFinite ψ := by
  intro h hh i
  refine Summable.of_nonneg_of_le (fun μ => by unfold countWeight; positivity) ?_
    ((fock_mass (ψ h).val).summable.mul_left (M/h))
  intro μ
  change countWeight i (ψ h) μ ≤ M/h * ‖(ψ h).val μ‖^2
  by_cases ha : (ψ h).val μ = 0
  · simp [countWeight,ha]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [le_div_iff₀ hh,mul_comm]
  exact hc.le hh _ _ ha

theorem Ceiling.deviation (hc : Ceiling M ψ) (hp : Localized α ψ) (i : Fin 5)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      L1At (fun μ => h * (μ.count (mode i):ℝ)) (ψ h).val (‖α (mode i)‖^2) δ := by
  let z := ‖α (mode i)‖^2
  let C := |M|+z
  have hc' : 0 ≤ C := by unfold C z; positivity
  let η := (δ/2)/(C+1)
  have hη : 0 < η := by unfold η; positivity
  have hb : C*η ≤ δ/2 := by
    have hmul : η*(C+1) = δ/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  have he := Metric.tendsto_nhds.mp (hp.occupation_limit (mode i)) (δ/2) (half_pos hd)
  filter_upwards [self_mem_nhdsWithin,eventually_probability.mp he η hη] with h hh hs
  change 0 < h at hh
  intro E
  let f := fun μ : AllOcc => h * (μ.count (mode i) : ℝ)
  let P := fun μ => dist (f μ) z < δ/2
  rw [← Finset.sum_filter_add_sum_filter_not E P]
  apply le_trans _ (add_halves δ).le
  apply add_le_add
  · have hu := fock_mass (ψ h).val
    have hm := (hu.summable.sum_le_tsum (E.filter P) (fun _ _ => sq_nonneg _)).trans_eq hu.tsum_eq
    rw [Submodule.norm_coe,hp.unit h hh,one_pow] at hm
    refine le_trans ?_ (mul_le_of_le_one_right (half_pos hd).le hm)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun μ hμ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simpa only [Real.dist_eq] using (show dist (f μ) z < δ/2 from (Finset.mem_filter.mp hμ).2).le
  · have hm := hs (E.filter fun μ => ¬ P μ) (fun _ hμ => (Finset.mem_filter.mp hμ).2)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hm hc').trans hb)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro μ _
    by_cases ha : (ψ h).val μ = 0
    · simp [ha]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hl := hc.le hh i μ ha
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rwa [abs_of_nonneg (by positivity),abs_of_nonneg ((by positivity : 0 ≤ h *
        (μ.count (mode i) : ℝ)).trans hl)]
    · rw [abs_of_nonneg (sq_nonneg _)]

#print axioms Ceiling.le
#print axioms Ceiling.finite
#print axioms Ceiling.deviation

end ADM.Quantum.Sharp.Free
