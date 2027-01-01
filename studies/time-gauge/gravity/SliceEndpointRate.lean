import SliceEndpointFixed
import SliceEndpointStateRoot

/-! # The rate is fixed by the zeroth-order identity once the cone is fixed -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Endpoint
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable (m : Mean Ω) (p : Band Ω)


omit [CompactSpace Ω] in
theorem Band.width_pos (ξ : Ω) : 0 < p.widthSq ξ :=
  sq_pos_of_pos (half_pos (sub_pos.mpr (p.gap ξ)))

omit [CompactSpace Ω] in
theorem Band.at_origin {A : Type} [NormedRing A] [NormedSpace ℝ A]
    {D : C(Ω,ℝ) →L[ℝ] A} (hl : p.Law D) :
    D (p.r * p.r * p.widthSq) = D p.r * D (p.r * p.widthSq) := by
  obtain ⟨X,Y,Z,⟨hx,hy,hz⟩,he⟩ := hl.self_of_nhds
  have hx' : X = p.r := by ext ξ; simp [hx,q]
  have hy' : Y = p.r * p.widthSq := by ext ξ; simp [hy,q,Band.widthSq]
  have hz' : Z = p.r * p.r * p.widthSq := by ext ξ; simp [hz,q,Band.widthSq,sq]
  rwa [hx',hy',hz',eq_comm] at he

theorem Mean.width_moment (hl : p.Law m.avg) {ξ : Ω} (hξ : ξ ∈ m.support)
    (f : C(Ω,ℝ)) : m.avg (f * p.widthSq) = m.avg f * p.widthSq ξ := by
  rw [mul_comm (m.avg f),← smul_eq_mul (p.widthSq ξ) (m.avg f),← map_smul]
  apply m.congr
  intro η hη
  obtain ⟨ha,hb⟩ := m.endpoints p hl hη hξ
  change f η * halfSq (p.a η) (p.b η) = halfSq (p.a ξ) (p.b ξ) * f η
  rw [ha,hb,mul_comm]

theorem Mean.variance (hl : p.Law m.avg) :
    m.avg (p.r*p.r) = m.avg p.r * m.avg p.r := by
  obtain ⟨ξ,hξ⟩ := m.nonempty
  have he := p.at_origin hl
  rw [m.width_moment p hl hξ,m.width_moment p hl hξ,← mul_assoc] at he
  exact mul_right_cancel₀ (p.width_pos ξ).ne' he

theorem Mean.rate (hl : p.Law m.avg) {ξ : Ω} (hξ : ξ ∈ m.support) :
    p.r ξ = m.avg p.r := by
  let a := m.avg p.r
  let u := p.r - a • (1 : C(Ω,ℝ))
  have h : m.avg (u*u) = 0 := by
    simp only [u,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,map_sub,
      map_smul,m.one,m.variance p hl,smul_eq_mul,a]
    ring
  have hz := m.on_support (f:=u*u) (fun η => mul_self_nonneg (u η)) h hξ
  have hu : u ξ = 0 := mul_self_eq_zero.mp hz
  simpa [u,a,sub_eq_zero] using hu
#print axioms Band.width_pos
#print axioms Band.at_origin
#print axioms Mean.width_moment
#print axioms Mean.variance
#print axioms Mean.rate

end Endpoint

end ADM.Slice
