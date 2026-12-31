import SliceSignedAxisRows
import SliceSignedAxisDet
import SliceSignedWitness
import SliceSignedPencilEdge

/-! # Time orientation is fixed on the support of every two-direction mean -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Signed
open Endpoint (Mean q halfSq)
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable {p : Plane Ω} {m : Mean Ω} {v w : ℝ × ℝ} (a : p.Axes m v w)

theorem Plane.Axes.law (hl : p.Law m) : a.pencil.Law m := by
  have hi : ∀ᶠ t in 𝓝 (0:ℝ), |t| < 1 :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [hi, p.measured_rows m hl v w] with t ht h
  obtain ⟨G',X',Y',Z',T',hx,hy,hz,hg,hu,hr,hd⟩ := h
  obtain ⟨G,X,Y,Z,T,r⟩ := a.pencil.exists_rows ht
  have he {ξ : Ω} (hξ : ξ ∈ m.support) :
      X ξ = X' ξ ∧ Y ξ = Y' ξ ∧ Z ξ = Z' ξ := by
    rw [hx,hy,hz]
    exact a.rows_eq ht r hξ
  have hX : m.avg X = m.avg X' := m.congr fun _ hξ => (he hξ).1
  have hY : m.avg Y = m.avg Y' := m.congr fun _ hξ => (he hξ).2.1
  have hZ : m.avg Z = m.avg Z' := m.congr fun _ hξ => (he hξ).2.2
  have hG : m.avg G = m.avg G' := m.congr fun ξ hξ => by
    rw [a.pencil.radial ht r ξ,hg,(he hξ).1,a.root_eq t hξ]
  have hT : m.avg T = m.avg T' := m.congr fun ξ hξ => by
    rw [a.pencil.determinant ht r ξ,hu,(he hξ).1,(he hξ).2.1,(he hξ).2.2,a.root_eq t hξ]
  have hF : m.avg (a.pencil.band.root t) = m.avg (p.d (t • v)) :=
    m.congr fun _ hξ => a.root_eq t hξ
  refine ⟨G,X,Y,Z,T,r,?_⟩
  unfold Pencil.Equations
  rw [hF,hX,hY,hZ,hG,hT]
  exact ⟨hr,hd⟩

/-- A scalar reading satisfying the tilt law on a neighborhood in two
independent directions cannot charge both time orientations. -/
theorem Plane.orientation (p : Plane Ω) (m : Mean Ω) (hl : p.Law m) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ ξ ∈ m.support, 0 < σ*p.r ξ := by
  obtain ⟨l,v,w,hl',a⟩ := p.normalized m hl
  exact a.pencil.orientation m a.regular (a.law hl')
#print axioms Plane.Axes.law
#print axioms Plane.orientation

end Signed

end ADM.Slice
