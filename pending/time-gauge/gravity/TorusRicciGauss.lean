import TorusRicciCurvature
import TorusRicciIsotropy

/-! # A spatial sector of the spacetime curvature detects anisotropic expansion -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

namespace Slice.Canonical
variable {m : Slice} {Λ t : ℝ} (h : m.Canonical Λ t)
include h

theorem spatial_curvature (x : Point) (i j k l : I) :
    curvature m.G (some i) (some j) (some k) (some l) (t,x) =
      m.K t i k * m.lowered t j l - m.K t i l * m.lowered t j k := by
  simp [curvature,G,partialD,Fintype.sum_option,E,D]
  field_simp [h.sign]

omit h in
private theorem contracted_minor (B : M) (a b : ℝ) (j k l : I) :
    (∑ r, m.b t j r * (a * B r l - b * B r k)) =
      a * (m.b t * B) j l - b * (m.b t * B) j k := by
  simp only [Matrix.mul_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A space-form curvature on the spatial indices forces a scalar second
exterior power. This uses the inverse of the actual spatial metric. -/
theorem isotropic (x : Point) {κ : ℝ} (hk : κ ≠ 0)
    (he : ∀ i j k l, curvature m.G (some i) (some j) (some k) (some l) (t,x) =
      κ * ((1:M) i k * m.q t j l - (1:M) i l * m.q t j k)) :
    m.K t = m.K t 0 0 • (1:M) := by
  have hv : UniformMinors (m.K t) κ := by
    intro i j k l
    have he' (r : I) := (h.spatial_curvature x i r k l).symm.trans (he i r k l)
    have he'' := Finset.sum_congr (s₁ := Finset.univ) rfl fun r _ =>
      congrArg (m.b t j r * ·) (he' r)
    simp only [mul_left_comm (m.b t j _) κ _] at he''
    rw [← Finset.mul_sum,contracted_minor,contracted_minor,h.inv,
      lowered,← Matrix.mul_assoc,h.inv,one_mul] at he''
    exact he''
  exact hv.scalar hk

end Slice.Canonical

#print axioms Slice.Canonical.spatial_curvature
#print axioms Slice.Canonical.isotropic
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
