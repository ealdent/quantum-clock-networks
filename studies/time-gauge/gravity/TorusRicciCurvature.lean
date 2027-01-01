import TorusRicciConnection
import TorusRicciContractions

/-! # Contraction of the four-dimensional curvature tensor -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

namespace Slice
variable (m : Slice) (t : ℝ) (x : Point)

theorem time_contraction : contraction m.G none none (t,x) = m.timeTerm t := by
  simp [contraction,curvature,G,Fintype.sum_option,partialD,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,timeTerm,Matrix.trace,Matrix.mul_apply,
    ← Finset.mul_sum]
  have he : (∑ i, ∑ j, m.D t j i * m.D t i j) = ∑ i, ∑ j, m.D t i j * m.D t j i :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  ring

theorem mixed_contraction (i : I) :
    contraction m.G none (some i) (t,x) = 0 ∧ contraction m.G (some i) none (t,x) = 0 := by
  simp [contraction,curvature,G,Fintype.sum_option,partialD]

theorem space_contraction (i j : I) :
    contraction m.G (some i) (some j) (t,x) = m.spaceTerm t i j := by
  simp [contraction,curvature,G,Fintype.sum_option,partialD,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,spaceTerm,Matrix.trace,Matrix.mul_apply,
    ← Finset.mul_sum]
  have he : (∑ k, m.D t k i * m.E t j k) = ∑ k, m.E t j k * m.D t k i :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  ring

variable {t m} {Λ : ℝ}

theorem Canonical.contracted (h : m.Canonical Λ t) (i j : Axis) :
    contraction m.G i j (t,x) = Λ * m.metric i j (t,x) := by
  cases i <;> cases j
  · rw [time_contraction,h.time_eq]
    rfl
  · rw [(mixed_contraction m t x _).1]
    exact (mul_zero Λ).symm
  · rw [(mixed_contraction m t x _).2]
    exact (mul_zero Λ).symm
  · rw [space_contraction,h.space_eq]
    rfl

theorem ric_eq (h : ∀ᶠ r in 𝓝 t, m.Canonical Λ r) (i j : Axis) :
    ric m.metric m.inverse i j (t,x) = Λ * m.metric i j (t,x) := by
  have he := h.mono fun r hr => hr.connection
  rw [← h.self_of_nhds.contracted x i j]
  unfold ric contraction
  exact Finset.sum_congr rfl fun k _ => curvature_eq he x k i k j

end Slice
#print axioms Slice.ric_eq
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
