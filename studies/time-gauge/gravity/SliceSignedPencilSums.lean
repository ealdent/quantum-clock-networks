import SliceSignedPencilNumerator
import SliceSignedSeries
import SliceEndpointProduct

/-! # Convergent expansions for every row inside the characteristic interval -/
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

def Pencil.xx (n : ℕ) : ℝ := H m p.band.a p.band.b p.long 0 0 n
def Pencil.xy (n : ℕ) : ℝ := H m p.band.a p.band.b p.off p.slope 0 n
def Pencil.yy (n : ℕ) : ℝ := H m p.band.a p.band.b p.zz₀ p.zz₁ p.zz₂ n
def Pencil.curv (n : ℕ) : ℝ := J m p.band.a p.band.b (p.long*p.weight) n
def Pencil.square : ℕ → ℝ := conv (p.band.F m) (p.band.F m)

structure Pencil.Sums (t : ℝ) (G X Y Z T : C(Ω,ℝ)) : Prop where
  speed : HasSum (fun n => p.band.F m n*t^n) (m.avg (p.band.root t))
  g : HasSum (fun n => p.band.G m n*t^n) (m.avg G)
  x : HasSum (fun n => p.xx m n*t^n) (m.avg X)
  y : HasSum (fun n => p.xy m n*t^n) (m.avg Y)
  z : HasSum (fun n => p.yy m n*t^n) (m.avg Z)
  j : HasSum (fun n => p.curv m n*t^n) (m.avg T)

theorem Pencil.sums (hr : p.Regular m) {t : ℝ} (ht : |t| < 1)
    {G X Y Z T : C(Ω,ℝ)} (h : p.Rows t G X Y Z T) :
    p.Sums m t G X Y Z T := by
  refine ⟨p.band.F_sum m hr.1 p.pos ht.le,p.band.G_sum m hr.1 p.pos ht G h.speed.2.1,
    ?_,?_,?_,?_⟩
  · exact (hr.1.H_sum p.pos p.band.gap p.long 0 0 ht X (fun ξ => by
      simp only [h.xx, ContinuousMap.zero_apply, zero_mul,add_zero]; rfl)).1
  · exact (hr.1.H_sum p.pos p.band.gap p.off p.slope 0 ht Y (fun ξ => by
      simp only [h.xy,p.line_apply,ContinuousMap.zero_apply,zero_mul,add_zero]; rfl)).1
  · exact (hr.1.H_sum p.pos p.band.gap p.zz₀ p.zz₁ p.zz₂ ht Z (fun ξ => by
      rw [h.yy,p.zz]
      have hq := p.rad_pos ht ξ
      have hl := p.long_pos ξ
      change _ = _ / p.rad t ξ
      field_simp)).1
  · exact (hr.1.J_sum p.pos p.band.gap (p.long*p.weight) ht T h.det).1
#print axioms Pencil.sums

end Signed

end ADM.Slice
