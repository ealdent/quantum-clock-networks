import GowdyBinaryExt
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Measurable families of binary records and decoded mixtures

The finite measures may have parameter-dependent mass. An almost-sure
decoder therefore recovers the mixing measure weighted by this mass. -/

noncomputable section
namespace ADM.Gowdy.Binary
open MeasureTheory Set
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 150000

variable {α : Type*} [MeasurableSpace α]

/-- Measurability of real weights for all finite prefix events suffices
for measurability as a measure-valued function. -/
theorem measurable_record_of_prefix {P : α → Measure (ℕ → Bool)}
    [∀ a, IsFiniteMeasure (P a)]
    (h : ∀ (N : ℕ) (S : Finset (Fin N → Bool)),
      Measurable fun a => (P a).real {ω | Bits.prefix N ω ∈ S}) :
    Measurable P := by
  classical
  have hm (s : Set (ℕ → Bool)) (hs : s ∈ measurableCylinders (fun _ : ℕ => Bool)) :
      Measurable fun a => P a s := by
    rw [measurableCylinders_nat] at hs
    simp only [mem_iUnion, mem_singleton_iff] at hs
    obtain ⟨n, T, _, rfl⟩ := hs
    let pick (e : Fin (n+1) → Bool) (i : Finset.Iic n) : Bool :=
      e ⟨i.val, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property)⟩
    let S : Finset (Fin (n+1) → Bool) := Finset.univ.filter (fun e => pick e ∈ T)
    have he : cylinder (α := fun _ : ℕ => Bool) (Finset.Iic n) T =
        {ω | Bits.prefix (n+1) ω ∈ S} := by
      ext ω
      simp only [mem_cylinder, mem_setOf_eq, S, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [he]
    simpa only [ofReal_measureReal (measure_ne_top _ _)] using (h (n+1) S).ennreal_ofReal
  exact Measurable.measure_of_isPiSystem generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders hm (hm univ (univ_mem_measurableCylinders _))

theorem measurable_record_of_prefix_sets {P : α → Measure (ℕ → Bool)}
    [∀ a, IsFiniteMeasure (P a)]
    (h : ∀ (N : ℕ) (S : Set (Fin N → Bool)),
      Measurable fun a => (P a).real (Bits.prefix N ⁻¹' S)) :
    Measurable P :=
  measurable_record_of_prefix (fun n S => h n (↑S))

variable {β : Type*} [MeasurableSpace β] {μ : Measure α}
  {P : α → Measure β} {decoder : β → α}

/-- Conditional decoding outside a null set of parameters suffices.
No global bound or normalization of the conditional masses is required. -/
theorem map_bind_decoder_ae (hP : AEMeasurable P μ) (hd : Measurable decoder)
    (hg : ∀ᵐ a ∂μ, decoder =ᵐ[P a] fun _ => a) :
    (μ.bind P).map decoder = μ.withDensity (fun a => P a univ) := by
  ext S hS
  rw [Measure.map_apply hd hS, Measure.bind_apply (hd hS) hP,
    withDensity_apply _ hS, ← lintegral_indicator hS]
  refine lintegral_congr_ae ?_
  filter_upwards [hg] with a ha
  have he : decoder ⁻¹' S =ᵐ[P a] (fun _ : β => a) ⁻¹' S := by
    filter_upwards [ha] with b hb
    exact congrArg (fun z => z ∈ S) hb
  rw [measure_congr he]
  by_cases h : a ∈ S
  · rw [preimage_const_of_mem h, indicator_of_mem h]
  · rw [preimage_const_of_notMem h, measure_empty, indicator_of_notMem h]

theorem map_bind_decoder (hP : Measurable P) (hd : Measurable decoder)
    (hg : ∀ᵐ a ∂μ, decoder =ᵐ[P a] fun _ => a) :
    (μ.bind P).map decoder = μ.withDensity (fun a => P a univ) :=
  map_bind_decoder_ae hP.aemeasurable hd hg

#print axioms measurable_record_of_prefix
#print axioms measurable_record_of_prefix_sets
#print axioms map_bind_decoder_ae
#print axioms map_bind_decoder

end ADM.Gowdy.Binary
