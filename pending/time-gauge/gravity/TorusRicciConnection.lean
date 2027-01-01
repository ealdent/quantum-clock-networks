import TorusRicciExpansion
import TorusRicciGeometry

/-! # Christoffel symbols of the canonical homogeneous spacetime -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

namespace Slice.Canonical
variable {m : Slice} {t Λ : ℝ} (h : m.Canonical Λ t)
include h

private theorem time_deriv : deriv (fun r => (m.N r)^2) t = 2 * m.N t * deriv m.N t := by
  simpa using (h.diff.hasDerivAt.pow 2).deriv

private theorem raise (i j : I) :
    (∑ k, m.b t i k * deriv (fun r => m.q r k j) t) / 2 = m.D t i j := by
  have he : m.b t * ((2*m.N t) • m.lowered t) = (2:ℝ) • m.D t := by
    rw [lowered,Matrix.mul_smul,← Matrix.mul_assoc,h.inv,one_mul,D,smul_smul]
  simp only [fun k => (h.metric k j).deriv]
  rw [← Matrix.mul_apply,he,Matrix.smul_apply,smul_eq_mul]
  ring

theorem connection (x : Point) (i j k : Axis) :
    christoffel m.metric m.inverse i j k (t,x) = m.G i j k (t,x) := by
  unfold Slice.metric Slice.inverse
  cases i <;> cases j <;> cases k <;>
    simp [christoffel,Fintype.sum_option,block,partialD,G]
  · rw [h.time_deriv,a]
    field_simp [h.sign]
  · rename_i i j
    rw [(h.metric i j).deriv,E,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
    field_simp [h.sign]
  · exact h.raise _ _
  · exact h.raise _ _

end Slice.Canonical
#print axioms Slice.Canonical.connection
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
