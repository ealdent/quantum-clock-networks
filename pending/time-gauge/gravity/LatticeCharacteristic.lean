import LatticeCharacteristicKernel
import LatticeCharacteristicLevel

/-! # Characteristics of the ADM pullback after the volume shift

All statements concern the given finite input chart. They use the full
Hamiltonian of the reconstruction and hold throughout its open box.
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
open LatticeReduced (dVol)
variable {s c : ℝ} (u : Chart S s c) {d v : Input S}

/-- Remove the exact volume contribution from the actual ADM pullback. -/
def Chart.reducedLiouville (d v : Input S) : ℝ :=
  u.liouville d v - c * dVol (u.z d) (u.tangent d v)

theorem Chart.reducedLiouville_eq (hd : Inside s u.t d) (v : Input S) :
    u.reducedLiouville d v = reducedOneForm (-4/c) u.H d v := by
  rw [Chart.reducedLiouville, u.canonical hd, reducedOneForm, HJ.Flow.hubble]
  simp only [ttLiouville, LinearMap.mk₂_apply, Fin.sum_univ_two]
  field_simp [u.branch]
  ring

/-- Use equality on a neighborhood, since equality at a point would
not identify derivatives of the two one-forms. -/
theorem Chart.reducedLiouville_germ (hd : Inside s u.t d) (v : Input S) :
    (fun y => u.reducedLiouville y v) =ᶠ[𝓝 d] fun y => reducedOneForm (-4/c) u.H y v :=
  hd.nhds.mono fun _ hy => u.reducedLiouville_eq hy v

theorem Chart.reducedLiouville_hasFDerivAt (hd : Inside s u.t d) (v : Input S) :
    HasFDerivAt (fun y => u.reducedLiouville y v)
      (((ttLiouville S).flip v).toContinuousLinearMap - v.1 • ((-4/c) • fderiv ℝ u.H d)) d :=
  HasFDerivAt.congr_of_eventuallyEq
    (reducedOneForm_hasFDerivAt (-4/c) ((u.smooth_at hd).differentiableAt (by simp)) v)
    (u.reducedLiouville_germ hd v)

theorem Chart.minusExterior_reducedLiouville (hd : Inside s u.t d) (v w : Input S) :
    minusExterior u.reducedLiouville d v w = reducedOmega (-4/c) u.H d v w := by
  rw [← minusExterior_reduced (-4/c) ((u.smooth_at hd).differentiableAt (by simp)),
    minusExterior, minusExterior, (u.reducedLiouville_germ hd v).fderiv_eq,
    (u.reducedLiouville_germ hd w).fderiv_eq]

/-- The overlap identity supplies a germ at every interior input. -/
theorem Chart.translation_germ (hd : Inside s u.t d) :
    ∀ᶠ a in 𝓝 (0 : Point), u.H (action a d) = u.H d :=
  (invariant_germ_of_neighborhood (U := {y | Inside s u.t y}) hd.nhds
    (fun _ h a e => u.invariant_on a h e)).self_of_nhds

theorem Chart.characteristic_reduced (hd : Inside s u.t d) (v : Input S) :
    IsCharacteristic u.reducedLiouville d v ↔
      IsCharacteristic (reducedOneForm (-4/c) u.H) d v := by
  simp only [IsCharacteristic, u.minusExterior_reducedLiouville hd,
    minusExterior_reduced (-4/c) ((u.smooth_at hd).differentiableAt (by simp))]

theorem Chart.characteristic_span (hd : Inside s u.t d) (v : Input S) :
    IsCharacteristic u.reducedLiouville d v ↔ v ∈ characteristicSpan (-4/c) u.H d :=
  (u.characteristic_reduced hd v).trans (LatticeChart.characteristic_span (-4/c)
    ((u.smooth_at hd).differentiableAt (by simp)) (u.translation_germ hd) v)

theorem Chart.characteristic_iff (hd : Inside s u.t d) (v : Input S) :
    IsCharacteristic u.reducedLiouville d v ↔
      ∃ a : Vec ℝ, v = v.1 • canonicalField (-4/c) u.H d +
        ∑ j : I, a j • translationVelocity j d :=
  (u.characteristic_span hd v).trans (mem_characteristicSpan (-4/c) u.H d v)

theorem Chart.characteristic_unit_iff (hd : Inside s u.t d) (hs : v.1 = 1) :
    IsCharacteristic u.reducedLiouville d v ↔
      ∃ a : Vec ℝ, v = canonicalField (-4/c) u.H d + ∑ j : I, a j • translationVelocity j d := by
  rw [u.characteristic_iff hd v, hs, one_smul]

/-- At any common clock speed the difference is purely a translation. -/
theorem Chart.characteristic_difference (hd : Inside s u.t d) {w : Input S}
    (hv : IsCharacteristic u.reducedLiouville d v)
    (hw : IsCharacteristic u.reducedLiouville d w) (hs : v.1 = w.1) :
    ∃ a : Vec ℝ, v - w = ∑ j : I, a j • translationVelocity j d := by
  have hz := (characteristicSpan (-4/c) u.H d).sub_mem
    ((u.characteristic_span hd v).mp hv) ((u.characteristic_span hd w).mp hw)
  obtain ⟨a,ha⟩ := (mem_characteristicSpan (-4/c) u.H d (v - w)).mp hz
  exact ⟨a, by simpa only [Prod.fst_sub, hs, sub_self, zero_smul, zero_add] using ha⟩

theorem Chart.characteristic_test_eq (hd : Inside s u.t d) {w : Input S}
    (hv : IsCharacteristic u.reducedLiouville d v)
    (hw : IsCharacteristic u.reducedLiouville d w) (hs : v.1 = w.1)
    {F : Input S → ℝ} (hF : DifferentiableAt ℝ F d)
    (hfi : ∀ᶠ a in 𝓝 (0 : Point), F (action a d) = F d) :
    fderiv ℝ F d v = fderiv ℝ F d w := by
  obtain ⟨a,ha⟩ := u.characteristic_difference hd hv hw hs
  rw [← sub_eq_zero, ← map_sub, ha, map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_smul, translation_fderiv_zero hF hfi, smul_zero]

/-- Any invariant scalar test has the canonical derivative at unit clock speed. -/
theorem Chart.characteristic_unit_test (hd : Inside s u.t d)
    (hv : IsCharacteristic u.reducedLiouville d v) (hs : v.1 = 1)
    {F : Input S → ℝ} (hF : DifferentiableAt ℝ F d)
    (hfi : ∀ᶠ a in 𝓝 (0 : Point), F (action a d) = F d) :
    fderiv ℝ F d v = fderiv ℝ F d (canonicalField (-4/c) u.H d) := by
  simpa only [hs, one_mul] using characteristic_test
    ((u.smooth_at hd).differentiableAt (by simp)) (u.translation_germ hd)
    ((u.characteristic_reduced hd v).mp hv) hF hfi

/-- A neighborhood version using the common smooth and invariant germs. -/
theorem Chart.characteristic_near :
    ∀ᶠ d in 𝓝 ((s,0,0) : Input S), ∀ v : Input S,
      IsCharacteristic u.reducedLiouville d v ↔
        v ∈ characteristicSpan (-4/c) u.H d := by
  filter_upwards [u.near, u.smooth, u.invariant] with d hd hH hi v
  exact (u.characteristic_reduced hd v).trans (LatticeChart.characteristic_span (-4/c)
    (hH.differentiableAt (by simp)) hi v)

#print axioms Chart.reducedLiouville_eq
#print axioms Chart.reducedLiouville_hasFDerivAt
#print axioms Chart.minusExterior_reducedLiouville
#print axioms Chart.translation_germ
#print axioms Chart.characteristic_span
#print axioms Chart.characteristic_iff
#print axioms Chart.characteristic_unit_iff
#print axioms Chart.characteristic_difference
#print axioms Chart.characteristic_test_eq
#print axioms Chart.characteristic_unit_test
#print axioms Chart.characteristic_near
end ADM.Quantum.LatticeChart
