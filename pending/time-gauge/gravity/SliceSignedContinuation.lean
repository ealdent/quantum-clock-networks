import SliceSignedPencilSums
import SliceSignedPencilLower

/-! # Power series continue the two tested identities to all interior tilts -/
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
variable (p : Pencil Ω) (m : Mean Ω)

def Pencil.Defect (n : ℕ) : ℝ :=
    conv (p.xx m) (p.yy m) n - conv (p.xy m) (p.xy m) n

theorem Pencil.partial_identities {t : ℝ} {G X Y Z T : C(Ω,ℝ)}
    (h : p.Sums m t G X Y Z T) :
    HasSum (fun n => conv (p.band.F m) (p.band.G m) n * t^n)
      (m.avg (p.band.root t) * m.avg G) ∧
    HasSum (fun n => conv (p.square m) (p.curv m) n * t^n)
      ((m.avg (p.band.root t))^2 * m.avg T) ∧
    HasSum (fun n => p.Defect m n * t^n)
      (m.avg X*m.avg Z-(m.avg Y)^2) := by
  refine ⟨Endpoint.coeff_mul h.speed h.g,?_,?_⟩
  · rw [sq]
    have hh : HasSum (fun n => p.square m n*t^n)
        (m.avg (p.band.root t)*m.avg (p.band.root t)) :=
      Endpoint.coeff_mul h.speed h.speed
    exact Endpoint.coeff_mul hh h.j
  · simp only [Pencil.Defect,sub_mul,sq]
    exact (Endpoint.coeff_mul h.x h.z).sub (Endpoint.coeff_mul h.y h.y)

theorem Pencil.compare (hr : p.Regular m) (hl : p.Law m) :
    (∀ n, conv (p.band.F m) (p.band.G m) n = p.xx m n) ∧
    (∀ n, conv (p.square m) (p.curv m) n = p.Defect m n) := by
  have hi : ∀ᶠ t in 𝓝 (0:ℝ), |t| < 1 :=
    (continuous_abs.continuousAt).eventually (gt_mem_nhds (by simp))
  constructor
  · apply Endpoint.scalars_unique
    filter_upwards [hl,hi] with t h ht
    obtain ⟨G,X,Y,Z,T,rows,he, _⟩ := h
    have s := p.sums m hr ht rows
    exact ⟨_,he ▸ (p.partial_identities m s).1,s.x⟩
  · apply Endpoint.scalars_unique
    filter_upwards [hl,hi] with t h ht
    obtain ⟨G,X,Y,Z,T,rows,_,he⟩ := h
    obtain ⟨_,hs,hd⟩ := p.partial_identities m (p.sums m hr ht rows)
    exact ⟨_,hs,he.symm ▸ hd⟩

theorem Pencil.extend (hr : p.Regular m) (hl : p.Law m) : p.OpenLaw m := by
  obtain ⟨h₁,h₂⟩ := p.compare m hr hl
  intro t ht h1
  have hab : |t| < 1 := by rwa [abs_of_pos ht]
  obtain ⟨G,X,Y,Z,T,rows⟩ := p.exists_rows hab
  have s := p.sums m hr hab rows
  obtain ⟨hG,hT,hX⟩ := p.partial_identities m s
  simp only [h₁] at hG
  simp only [h₂] at hT
  exact ⟨G,X,Y,Z,T,rows,hG.unique s.x,hT.unique hX⟩
#print axioms Pencil.partial_identities
#print axioms Pencil.compare
#print axioms Pencil.extend

end Signed

end ADM.Slice
