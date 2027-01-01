import SliceEndpointBase

/-! # Scalar states and their support without a countability assumption -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Endpoint
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]


structure Mean (Ω : Type) [TopologicalSpace Ω] [CompactSpace Ω] where
  avg : C(Ω,ℝ) →L[ℝ] ℝ
  one : avg 1 = 1
  pos : ∀ f, (∀ ξ, 0 ≤ f ξ) → 0 ≤ avg f

variable (m : Mean Ω) {f g : C(Ω,ℝ)}

theorem Mean.mono (hf : ∀ ξ, f ξ ≤ g ξ) : m.avg f ≤ m.avg g := by
  have h := m.pos (g-f) (fun ξ => sub_nonneg.mpr (hf ξ))
  rwa [map_sub,sub_nonneg] at h

theorem Mean.const (a : ℝ) : m.avg (ContinuousMap.const Ω a) = a := by
  have he : ContinuousMap.const Ω a = a • (1:C(Ω,ℝ)) := by ext; simp
  rw [he,map_smul,m.one,smul_eq_mul,mul_one]

def Mean.support : Set Ω :=
  {ξ | ∀ u : C(Ω,ℝ), (∀ η, 0 ≤ u η) → m.avg u = 0 → u ξ = 0}

theorem Mean.compact : IsCompact m.support := by
  apply IsClosed.isCompact
  simp only [Mean.support,setOf_forall]
  exact isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq u.continuous continuous_const

theorem Mean.on_support (hf : ∀ ξ, 0 ≤ f ξ) (he : m.avg f = 0)
    {ξ : Ω} (hξ : ξ ∈ m.support) : f ξ = 0 := hξ f hf he
#print axioms Mean.mono
#print axioms Mean.const
#print axioms Mean.compact
#print axioms Mean.on_support

end Endpoint

end ADM.Slice
