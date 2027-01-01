import SliceSignedOperatorRows

/-! # Reading the first three coefficients of the unsigned product row -/
noncomputable section
namespace ADM.Slice.Signed
open Pair ContinuousMeter Filter Set
open Endpoint (q halfSq Mean readAlgebra mem_readAlgebra asMean)
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : Readout Ω E) (S : Set C(Ω,ℝ)) (p : Band Ω)

namespace Band

/-- Positive regardless of orientation. -/
def weight : C(Ω,ℝ) := p.r * p.r * p.widthSq

/-- This signed coefficient carries the orientation. -/
def signedWidth : C(Ω,ℝ) := p.r * p.widthSq

def total : C(Ω,ℝ) :=
  p.signedWidth * p.signedWidth + (3:ℝ) • (p.weight * p.mid * p.mid)

omit [CompactSpace Ω] in
theorem weight_pos (ξ : Ω) : 0 < p.weight ξ :=
  mul_pos (mul_self_pos.mpr (p.ne ξ)) (p.width_pos ξ)

private def row (t : ℝ) : C(Ω,ℝ) :=
  ⟨fun ξ => p.weight ξ / max (1/2) (q (p.a ξ) (p.b ξ) t),
    p.weight.continuous.div (by unfold q; fun_prop)
      (fun _ => (lt_max_of_lt_left (by norm_num : (0:ℝ) < 1/2)).ne')⟩

omit [CompactSpace Ω] in
private theorem row_continuous : Continuous p.row := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun v : ℝ × Ω => p.weight v.2 /
    max (1/2) (q (p.a v.2) (p.b v.2) v.1))
  apply Continuous.div
  · fun_prop
  · unfold q
    fun_prop
  · intro _
    exact (lt_max_of_lt_left (by norm_num : (0:ℝ) < 1/2)).ne'

omit [CompactSpace Ω] in
private theorem row_zero : p.row 0 = p.weight := by
  ext ξ
  simp [row,q,max_eq_right (by norm_num : (2:ℝ)⁻¹ ≤ 1)]

private theorem row_near :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ ξ, p.row t ξ * q (p.a ξ) (p.b ξ) t = p.weight ξ := by
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), ∀ ξ ∈ (univ : Set Ω), 1/2 < q (p.a ξ) (p.b ξ) t := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro ξ _
    have hc : Continuous (fun z : ℝ × Ω => q (p.a z.2) (p.b z.2) z.1) := by
      unfold q
      fun_prop
    exact (hc.continuousAt (x:=(0,ξ))).eventually (lt_mem_nhds (by norm_num [q]))
  filter_upwards [hs] with t h
  intro ξ
  have hx := h ξ (mem_univ ξ)
  change p.weight ξ / max (1/2) _ * _ = _
  rw [max_eq_right hx.le,div_mul_cancel₀ _ ((by norm_num : (0:ℝ) < 1/2).trans hx).ne']

private theorem row_read (hs : p.NormalReadings S) (hl : p.Law D.avg) :
    ∀ᶠ t in 𝓝 (0:ℝ), D.avg (p.row t) ∈ readAlgebra D S := by
  filter_upwards [p.row_near,p.positive_near,p.read_rows D S hs,hl] with t ht hp hm he
  obtain ⟨X,Y,Z,hXYZ,he⟩ := he
  obtain ⟨hX,hY⟩ := hm X Y Z hXYZ
  have hz : p.row t = Z := by
    ext ξ
    apply mul_right_cancel₀ (hp ξ).ne'
    rw [ht,hXYZ.2.2, mul_assoc,div_mul_cancel₀ _ (hp ξ).ne',sq]
    rfl
  rw [hz,← he]
  exact (readAlgebra D S).mul_mem hX hY

private def factorRow (t : ℝ) : C(Ω,ℝ) := (2:ℝ) • p.mid - t • (p.a * p.b)
private def first (t : ℝ) : C(Ω,ℝ) := p.factorRow t * p.row t
private def second (t : ℝ) : C(Ω,ℝ) :=
  (2:ℝ) • p.mid * p.first t - (p.a * p.b) * p.row t

private theorem first_continuous : Continuous p.first := by
  unfold first factorRow
  exact (continuous_const.sub (continuous_id.smul continuous_const)).mul p.row_continuous

private theorem second_continuous : Continuous p.second := by
  unfold second
  exact (continuous_const.mul p.first_continuous).sub (continuous_const.mul p.row_continuous)

private theorem row_first :
    ∀ᶠ t in 𝓝 (0:ℝ), p.row t = p.weight + t • p.first t := by
  filter_upwards [p.row_near] with t ht
  ext ξ
  rw [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,← ht]
  change p.row t ξ = p.row t ξ * ((1-p.a ξ*t)*(1-p.b ξ*t)) +
    t * ((2*((p.a ξ+p.b ξ)/2) - t*(p.a ξ*p.b ξ))*p.row t ξ)
  ring

private theorem row_second :
    ∀ᶠ t in 𝓝 (0:ℝ), p.first t = (2:ℝ) • (p.weight * p.mid) + t • p.second t := by
  filter_upwards [p.row_first] with t ht
  change ((2:ℝ) • p.mid - t • (p.a*p.b)) * p.row t =
    (2:ℝ) • (p.weight * p.mid) + t • ((2:ℝ) • p.mid * p.first t - (p.a*p.b) * p.row t)
  rw [sub_mul,smul_sub,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
     ← add_sub_assoc]
  rw [mul_comm p.weight,smul_comm t (2:ℝ),ht,mul_add,mul_smul_comm,smul_add]

omit [CompactSpace Ω] in
private theorem second_zero : p.second 0 = p.total := by
  rw [second,first,factorRow,p.row_zero,zero_smul,sub_zero]
  ext ξ
  simp only [total,signedWidth,weight,mid,widthSq,unit,Endpoint.Band.mid,
    Endpoint.Band.widthSq,halfSq,ContinuousMap.coe_mk,ContinuousMap.add_apply,
    ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sub_apply]
  ring

theorem read_moments (hs : p.NormalReadings S) (hl : p.Law D.avg) :
    D.avg p.signedWidth ∈ readAlgebra D S ∧ D.avg p.weight ∈ readAlgebra D S ∧
    D.avg (p.weight*p.mid) ∈ readAlgebra D S ∧ D.avg p.total ∈ readAlgebra D S := by
  have h0 := p.row_read D S hs hl
  have h1 := read_next D S p.first_continuous p.row_first h0
  have h2 := read_next D S p.second_continuous p.row_second h1
  refine ⟨p.read_second D S hs,?_,?_,?_⟩
  · simpa only [p.row_zero] using h0.self_of_nhds
  · apply read_unscale D S (by norm_num : (2:ℝ) ≠ 0)
    simpa only [p.row_second.self_of_nhds,zero_smul,add_zero] using h1.self_of_nhds
  · simpa only [p.second_zero] using h2.self_of_nhds

#print axioms weight_pos
#print axioms read_moments

end Band
end ADM.Slice.Signed
