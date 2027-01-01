import LatticeCharacteristicMoment
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The characteristic space on the linearized charge level

The annihilator of an intersection of finitely many kernels is the span
of their defining functionals. This argument also works when the rank
drops, so none of the generators are assumed independent.
-/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000

variable {S : Finset Site}

/-- A characteristic of the restriction of minus the exterior derivative
of θ to the linearized charge level. Both slots use this same subspace. -/
def IsCharacteristic (θ : Input S → Input S → ℝ) (d v : Input S) : Prop :=
  v ∈ momentKernel d ∧ ∀ w ∈ momentKernel d, minusExterior θ d v w = 0

/-- The proposed generators, with arbitrary real coefficients. -/
def characteristicSpan (κ : ℝ) (H : Input S → ℝ) (d : Input S) : Submodule ℝ (Input S) :=
  Submodule.span ℝ (insert (canonicalField κ H d)
    (Set.range fun j : I => translationVelocity j d))

/-- The clock component uniquely determines the coefficient of the
canonical field. The three translation coefficients need not be unique. -/
theorem mem_characteristicSpan (κ : ℝ) (H : Input S → ℝ) (d v : Input S) :
    v ∈ characteristicSpan κ H d ↔
      ∃ a : Vec ℝ, v = v.1 • canonicalField κ H d +
        ∑ j : I, a j • translationVelocity j d := by
  rw [characteristicSpan, Submodule.mem_span_insert]
  constructor
  · rintro ⟨r,z,hz,e⟩
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
    subst z
    have hr : v.1 = r := by
      simpa [Prod.fst_sum, translationVelocity, canonicalField] using congrArg Prod.fst e
    exact ⟨a, by rw [hr]; exact e⟩
  · rintro ⟨a,ha⟩
    exact ⟨v.1,_,(Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨a,rfl⟩,ha⟩

variable {H : Input S → ℝ} {d v : Input S}

theorem characteristicSpan_le_momentKernel (κ : ℝ) (hH : DifferentiableAt ℝ H d)
    (hi : ∀ᶠ u in 𝓝 (0 : Point), H (action u d) = H d) :
    characteristicSpan κ H d ≤ momentKernel d := by
  apply Submodule.span_le.mpr
  rintro _ (rfl | ⟨j,rfl⟩)
  · exact canonicalField_mem_momentKernel κ hH hi
  · exact translationVelocity_mem_momentKernel d j

/-- Even testing only against the linearized constraint already forces
membership in the span. The converse follows by contraction on generators. -/
theorem reducedOmega_annihilator_iff (κ : ℝ) (hH : DifferentiableAt ℝ H d)
    (hi : ∀ᶠ u in 𝓝 (0 : Point), H (action u d) = H d) (v : Input S) :
    (∀ w ∈ momentKernel d, reducedOmega κ H d v w = 0) ↔ v ∈ characteristicSpan κ H d := by
  let Ω := reducedOmega κ H d
  let L := fun j : I => Ω (translationVelocity j d)
  constructor
  · intro h
    have hk : (⨅ j, LinearMap.ker (L j)) ≤ LinearMap.ker (Ω v) := by
      intro w hw
      apply h
      rw [mem_momentKernel]
      funext j
      rw [← reducedOmega_translation κ hH hi]
      exact (Submodule.mem_iInf _).mp hw j
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (mem_span_of_iInf_ker_le_ker hk)
    let z := ∑ j : I, a j • translationVelocity j d
    have hz : Ω z = Ω v := by simpa only [z, map_sum, map_smul] using ha
    have he : Ω (v - z) = 0 := by rw [map_sub, hz, sub_self]
    have e := (reducedOmega_kernel_iff κ H d (v - z)).mp (fun w => LinearMap.congr_fun he w)
    exact Submodule.mem_span_insert.mpr ⟨(v - z).1,z,
      (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨a,rfl⟩,sub_eq_iff_eq_add.mp e⟩
  · intro hv w hw
    have hsub : characteristicSpan κ H d ≤ LinearMap.ker (Ω.flip w) := by
      apply Submodule.span_le.mpr
      rintro _ (rfl | ⟨j,rfl⟩)
      · exact reducedOmega_canonical κ H d w
      · exact (reducedOmega_translation κ hH hi j w).trans
          (congrFun ((mem_momentKernel d w).mp hw) j)
    exact hsub hv

theorem characteristic_span (κ : ℝ) (hH : DifferentiableAt ℝ H d)
    (hi : ∀ᶠ u in 𝓝 (0 : Point), H (action u d) = H d) (v : Input S) :
    IsCharacteristic (reducedOneForm κ H) d v ↔ v ∈ characteristicSpan κ H d := by
  simp only [IsCharacteristic, minusExterior_reduced κ hH,
    reducedOmega_annihilator_iff κ hH hi v]
  exact and_iff_right_of_imp (fun h => characteristicSpan_le_momentKernel κ hH hi h)

theorem characteristic_iff (κ : ℝ) (hH : DifferentiableAt ℝ H d)
    (hi : ∀ᶠ u in 𝓝 (0 : Point), H (action u d) = H d) (v : Input S) :
    IsCharacteristic (reducedOneForm κ H) d v ↔
      ∃ a : Vec ℝ, v = v.1 • canonicalField κ H d +
        ∑ j : I, a j • translationVelocity j d :=
  (characteristic_span κ hH hi v).trans (mem_characteristicSpan κ H d v)

theorem characteristic_unit_iff (κ : ℝ) (hH : DifferentiableAt ℝ H d)
    (hi : ∀ᶠ u in 𝓝 (0 : Point), H (action u d) = H d) (hs : v.1 = 1) :
    IsCharacteristic (reducedOneForm κ H) d v ↔
      ∃ a : Vec ℝ, v = canonicalField κ H d + ∑ j : I, a j • translationVelocity j d := by
  rw [characteristic_iff κ hH hi v, hs, one_smul]

/-- Invariant tests are insensitive to every translation contribution,
including at points with a nontrivial stabilizer. -/
theorem characteristic_test {κ : ℝ} (hH : DifferentiableAt ℝ H d)
    (hi : ∀ᶠ u in 𝓝 (0 : Point), H (action u d) = H d)
    (hv : IsCharacteristic (reducedOneForm κ H) d v) {F : Input S → ℝ}
    (hF : DifferentiableAt ℝ F d) (hfi : ∀ᶠ u in 𝓝 (0 : Point), F (action u d) = F d) :
    fderiv ℝ F d v = v.1 * fderiv ℝ F d (canonicalField κ H d) := by
  obtain ⟨a,ha⟩ := (characteristic_iff κ hH hi v).mp hv
  conv_lhs => rw [ha]
  simp only [map_add, map_sum, map_smul, translation_fderiv_zero hF hfi,
    mul_zero, Finset.sum_const_zero, add_zero, smul_eq_mul]

#print axioms mem_characteristicSpan
#print axioms characteristicSpan_le_momentKernel
#print axioms reducedOmega_annihilator_iff
#print axioms characteristic_span
#print axioms characteristic_iff
#print axioms characteristic_unit_iff
#print axioms characteristic_test
end ADM.Quantum.LatticeChart
