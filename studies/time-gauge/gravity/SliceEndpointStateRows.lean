import SliceEndpointState
import SliceEndpointStateRoot

/-! # The first four coefficients lie in the closed algebra of measured pulses -/
noncomputable section
namespace ADM.Slice.Endpoint
open Pair ContinuousMeter Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    (D : Readout Ω E) (S : Set C(Ω,ℝ))

theorem readAlgebra_closed : IsClosed (readAlgebra D S : Set (Op E)) :=
  Subalgebra.isClosed_topologicalClosure _

private theorem next_member {F G : ℝ → C(Ω,ℝ)} {a : C(Ω,ℝ)}
    (hc : Continuous G)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), F t = a + t • G t)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), D.avg (F t) ∈ readAlgebra D S) :
    ∀ᶠ t in 𝓝 (0:ℝ), D.avg (G t) ∈ readAlgebra D S := by
  have ha := hf.self_of_nhds
  rw [he.self_of_nhds,zero_smul,add_zero] at ha
  have ht (t : ℝ) (hz : t ≠ 0) (h : F t = a + t • G t)
      (hm : D.avg (F t) ∈ readAlgebra D S) : D.avg (G t) ∈ readAlgebra D S := by
    have hh := (readAlgebra D S).smul_mem ((readAlgebra D S).sub_mem hm ha) t⁻¹
    rwa [h,map_add,map_smul,add_sub_cancel_left,inv_smul_smul₀ hz] at hh
  have h₀ : D.avg (G 0) ∈ readAlgebra D S := by
    have hlim : Tendsto (fun t => D.avg (G t)) (𝓝[≠] (0:ℝ)) (𝓝 (D.avg (G 0))) :=
      (D.avg.continuous.comp hc).continuousAt.continuousWithinAt
    apply (readAlgebra_closed D S).mem_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
      hf.filter_mono nhdsWithin_le_nhds] with t hne ht' hmem
    exact ht t hne ht' hmem
  filter_upwards [he,hf] with t ht' hmem
  rcases eq_or_ne t 0 with rfl | hne
  · exact h₀
  · exact ht t hne ht' hmem

private theorem weighted_next {p : Band Ω} {F G : ℝ → C(Ω,ℝ)}
    (hc : Continuous G)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), F t = F 0 + t • G t)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), D.avg (p.r * F t) ∈ readAlgebra D S) :
    ∀ᶠ t in 𝓝 (0:ℝ), D.avg (p.r * G t) ∈ readAlgebra D S := by
  refine next_member D S (F:=fun t => p.r * F t) (G:=fun t => p.r * G t)
    (a:=p.r * F 0) (continuous_const.mul hc) ?_ hf
  filter_upwards [he] with t ht
  rw [ht,mul_add,mul_smul_comm]

private theorem unscale {a : ℝ} (ha : a ≠ 0) {V : C(Ω,ℝ)}
    (h : D.avg (a • V) ∈ readAlgebra D S) : D.avg V ∈ readAlgebra D S := by
  have he := (readAlgebra D S).smul_mem h a⁻¹
  rwa [map_smul,inv_smul_smul₀ ha] at he

namespace Band
variable (p : Band Ω)

/-- Reading the first row near zero suffices. No lower bound on the
characteristic speeds, operator commutation, or product law is needed. -/
theorem read_coefficients
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), ∃ X Y Z : C(Ω,ℝ), p.Rows t X Y Z ∧ X ∈ S) :
    D.avg p.r ∈ readAlgebra D S ∧
    D.avg (p.r * p.widthSq) ∈ readAlgebra D S ∧
    D.avg (p.r * p.widthSq * p.mid) ∈ readAlgebra D S ∧
    D.avg (p.r * p.widthSq * ((4:ℝ) • (p.mid*p.mid) + p.widthSq)) ∈ readAlgebra D S := by
  have h0 : ∀ᶠ t in 𝓝 (0:ℝ), D.avg (p.root t) ∈ readAlgebra D S := by
    filter_upwards [hs] with t ht
    obtain ⟨X,Y,Z,hr,hx⟩ := ht
    rw [show p.root t = X from ContinuousMap.ext (fun ξ => (hr.1 ξ).symm)]
    exact mem_readAlgebra D S hx
  have h1 := next_member D S (G:=fun t => p.r * p.ddOne t)
    (continuous_const.mul p.continuous_ddOne) (p.divided.mono fun _ h => h.1) h0
  have h2 := weighted_next D S (p:=p) (F:=p.ddOne) p.continuous_ddTwo
    (p.divided.mono fun _ h => h.2.1) h1
  have h3 := weighted_next D S (p:=p) (F:=p.ddTwo) p.continuous_ddThree
    (p.divided.mono fun _ h => h.2.2.1) h2
  have h4 := weighted_next D S (p:=p) (F:=p.ddThree) p.continuous_ddFour
    (p.divided.mono fun _ h => h.2.2.2) h3
  refine ⟨?_,?_,?_,?_⟩
  · have hh := h0.self_of_nhds
    rwa [p.divided.self_of_nhds.1,zero_smul,add_zero] at hh
  · have hh := h2.self_of_nhds
    rw [p.ddTwo_zero,mul_smul_comm] at hh
    exact unscale D S (by norm_num : (-1/2:ℝ) ≠ 0) hh
  · have hh := h3.self_of_nhds
    rw [p.ddThree_zero,mul_smul_comm,← mul_assoc] at hh
    exact unscale D S (by norm_num : (-1/2:ℝ) ≠ 0) hh
  · have hh := h4.self_of_nhds
    rw [p.ddFour_zero,mul_smul_comm,← mul_assoc] at hh
    exact unscale D S (by norm_num : (-1/8:ℝ) ≠ 0) hh

#print axioms read_coefficients
end Band
end ADM.Slice.Endpoint
