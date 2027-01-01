import GowdyVolumeUVFieldCenter

/-! # Finite decisions converge on every clock set of null boundary -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
variable {b L U : ℝ}


open VolumeUVDirect (constLift constLift_ae constLift_mean)
variable {x y : State} {N n : ℕ}

open Coherence (scalarTest Test)
variable {X Y : Book}


open ArealWindow (event)
variable {S : Set ℝ}

/-- A physically specified *finite* decision on the first N results. -/
def accept (S : Set ℝ) (N : ℕ) : Finset (Fin N → Bool) := by
  classical
  exact Finset.univ.filter (fun e => estimate e ∈ S)

theorem acceptance (S : Set ℝ) (N : ℕ) :
    {ω | Bits.prefix N ω ∈ accept S N} = result N ⁻¹' S := by
  classical
  ext ω
  simp [accept,result]

theorem decoder_avoids (X : Book) (hS : volume S = 0) :
    ∀ᵐ ω ∂record X, decoder ω ∉ S := by
  have ha : ArealWindow.law X ≪ volume := withDensity_absolutelyContinuous _ _
  have hb : ∀ᵐ b ∂(record X).map decoder, b ∉ S := by
    rw [record_decode,ae_iff]
    simpa only [not_not,setOf_mem_eq] using ha hS
  exact ae_of_ae_map decoder_measurable.aemeasurable hb

theorem decision_limit (hS : volume (frontier S) = 0) (X : Book) :
    ∀ᵐ ω ∂record X, ∀ᶠ N in atTop, Bits.prefix N ω ∈ accept S N ↔ decoder ω ∈ S := by
  filter_upwards [record_converges X,decoder_avoids X hS] with ω ht hb
  rw [← Set.mem_compl_iff,compl_frontier_eq_union_interior] at hb
  change ∀ᶠ N in atTop, ω ∈ {v | Bits.prefix N v ∈ accept S N} ↔ decoder ω ∈ S
  simp only [acceptance,mem_preimage]
  rcases hb with h|h
  · exact (ht.eventually (mem_interior_iff_mem_nhds.mp h)).mono fun _ hg =>
      iff_of_true hg (interior_subset h)
  · exact (ht.eventually (mem_interior_iff_mem_nhds.mp h)).mono fun _ hg =>
      iff_of_false hg (interior_subset h)

private theorem indicator_mass {μ : Measure Stream} {E : Set Stream} (hE : MeasurableSet E) :
    (∫ ω, E.indicator (fun _ => (1:ℝ)) ω ∂μ) = μ.real E := by
  rw [integral_indicator_const _ hE,smul_eq_mul,mul_one]

theorem mass_limit (hS : MeasurableSet S) (hs : volume (frontier S) = 0) (X : Book) :
    Tendsto (fun N => (Binary.joint meter N).mass X (accept S N))
      atTop (𝓝 (‖event hS X‖^2)) := by
  let E := fun N => {ω | Bits.prefix N ω ∈ accept S N}
  let D := decoder ⁻¹' S
  have hg (N) : MeasurableSet (E N) := Bits.cylinder_measurable _ _
  have hd : MeasurableSet D := decoder_measurable hS
  rw [← decoded_event hS X, ← indicator_mass hd]
  have he (N : ℕ) : (Binary.joint meter N).mass X (accept S N) =
      ∫ ω, (E N).indicator (fun _ => (1:ℝ)) ω ∂record X := by
    rw [indicator_mass (hg N),← record_mass]
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun N => (stronglyMeasurable_const.indicator (hg N)).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro N
    refine ae_of_all _ fun ω => ?_
    by_cases h : ω ∈ E N <;> simp [Set.indicator,h]
  · filter_upwards [decision_limit hs X] with ω h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with N hN
    change ω ∈ E N ↔ ω ∈ D at hN
    by_cases hv : ω ∈ E N
    · rw [Set.indicator_of_mem hv,Set.indicator_of_mem (hN.mp hv)]
    · rw [Set.indicator_of_notMem hv,Set.indicator_of_notMem (mt hN.mpr hv)]

#print axioms acceptance
#print axioms decoder_avoids
#print axioms decision_limit
#print axioms mass_limit

end ADM.Gowdy.VolumeUV.Field
