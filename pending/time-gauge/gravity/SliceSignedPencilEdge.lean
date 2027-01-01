import SliceSignedContinuation
import SliceSignedBoundary

/-! # A nonzero transverse metric excludes opposite signs on the same support -/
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

theorem Pencil.boundary_sum (hr : p.Regular m) :
    HasSum (p.square m) ((m.avg (p.band.root 1))^2) := by
  have hf := p.band.F_sum m hr.1 p.pos (show |(1:ℝ)| ≤ 1 by simp)
  rw [sq]
  simpa only [one_pow,mul_one] using (Endpoint.coeff_mul hf hf)

theorem Pencil.edge (hr : p.Regular m) (hl : p.Law m) :
    m.avg (p.band.root 1) = 0 := by
  have hk := hr.1
  obtain ⟨c,C,hc,_,hbound⟩ := hk.J_bounds p.pos p.band.gap p.positive_det
  obtain ⟨B,_,hx⟩ := hk.H_bound p.pos p.band.gap p.long 0 0
  have hy := hk.H_small p.pos p.band.gap p.zz₀ p.zz₁ p.zz₂ (p.no_pole m hr)
  have hz := hk.H_small p.pos p.band.gap p.off p.slope 0
    (fun ξ hξ he => by rw [hr.2 ξ hξ he,ContinuousMap.zero_apply, zero_add])
  obtain ⟨u,hu,hA⟩ := p.band.square_bound m hk p.pos
  apply sq_eq_zero_iff.mp
  refine determinant_limit (m:=M m p.band.a) (j:=p.curv m)
    (A:=p.square m) (x:=p.xx m) (y:=p.yy m) (z:=p.xy m) (C:=C) (B:=B)
    hk.M_pos (hk.J_pos p.pos p.band.gap p.positive_det) hk.M_mul hc
    (fun n => by rw [mul_assoc]; exact (hbound n).1)
    (fun n => by rw [mul_assoc]; exact (hbound n).2)
    (hk.J_ratio p.pos p.band.gap p.positive_det) (p.boundary_sum m hr) hu hA hx
    ?_ ?_ (p.compare m hr hl).2
  · simpa only [abs_div,abs_of_pos (hk.M_pos _),abs_zero] using hy.abs
  · simpa only [abs_div,abs_of_pos (hk.M_pos _),abs_zero] using hz.abs

theorem Pencil.orientation (hr : p.Regular m) (hl : p.Law m) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ ξ ∈ m.support, 0 < σ*p.band.r ξ := by
  have h := p.extend m hr hl
  refine p.band.boundary_orientation m hr.1 p.pos (p.edge m hr hl) (p.lower m h) ?_
  intro t ht h1
  obtain ⟨G,X,_,_,_,rows,he,_⟩ := h t ht h1
  exact ⟨G,X,rows.speed,he⟩
#print axioms Pencil.boundary_sum
#print axioms Pencil.edge
#print axioms Pencil.orientation

end Signed

end ADM.Slice
