import SliceSignedOperatorBase

/-! # Local normal readings determine the signed second row at every nearby tilt -/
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

/-- A continuous divided difference stays inside the closed algebra of readings. -/
theorem read_next {F G : ℝ → C(Ω,ℝ)} {a : C(Ω,ℝ)}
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
    apply (Endpoint.readAlgebra_closed D S).mem_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
      hf.filter_mono nhdsWithin_le_nhds] with t hne ht' hmem
    exact ht t hne ht' hmem
  filter_upwards [he,hf] with t ht' hmem
  rcases eq_or_ne t 0 with rfl | hne
  · exact h₀
  · exact ht t hne ht' hmem

theorem read_unscale {a : ℝ} (ha : a ≠ 0) {V : C(Ω,ℝ)}
    (h : D.avg (a • V) ∈ readAlgebra D S) : D.avg V ∈ readAlgebra D S := by
  have he := (readAlgebra D S).smul_mem h a⁻¹
  rwa [map_smul,inv_smul_smul₀ ha] at he

namespace Band

/-- The normalized quadratic coefficient is a measured operator even with
mixed signs of the rate. -/
theorem read_second (hs : p.NormalReadings S) :
    D.avg (p.r * p.widthSq) ∈ readAlgebra D S := by
  have h0 : ∀ᶠ t in 𝓝 (0:ℝ), D.avg (p.root t) ∈ readAlgebra D S :=
    ((p.normalReadings_iff S).mp hs).mono fun _ ht => mem_readAlgebra D S ht
  have h1 : ∀ᶠ t in 𝓝 (0:ℝ), p.root t = p.r + t • (p.r * p.unit.ddOne t) := by
    filter_upwards [p.unit.divided] with t h
    have he : p.root t = p.r * p.unit.root t := by
      ext ξ
      change p.r ξ * _ = p.r ξ * (1 * Real.sqrt (q (p.a ξ) (p.b ξ) t))
      rw [one_mul]
    rw [he,h.1,mul_add,mul_smul_comm,show p.unit.r = 1 from rfl,mul_one,one_mul]
  have h2 : ∀ᶠ t in 𝓝 (0:ℝ), p.r * p.unit.ddOne t =
      p.r * p.unit.ddOne 0 + t • (p.r * p.unit.ddTwo t) := by
    filter_upwards [p.unit.divided] with t h
    rw [h.2.1,mul_add,mul_smul_comm]
  have hm1 := read_next D S (G:=fun t => p.r * p.unit.ddOne t)
    (continuous_const.mul p.unit.continuous_ddOne) h1 h0
  have hm2 := (read_next D S (G:=fun t => p.r * p.unit.ddTwo t)
    (continuous_const.mul p.unit.continuous_ddTwo) h2 hm1).self_of_nhds
  rw [p.unit.ddTwo_zero,mul_smul_comm] at hm2
  exact read_unscale D S (by norm_num : (-1/2:ℝ) ≠ 0) hm2

private theorem recenter_gap {a b t : ℝ} (h : 0 < q a b t) :
    a/(1-a*t) - b/(1-b*t) = (a-b) / q a b t := by
  have ha := left_ne_zero_of_mul h.ne'
  have hb := right_ne_zero_of_mul h.ne'
  rw [div_sub_div _ _ ha hb]
  unfold q
  congr 1
  ring

variable {t : ℝ} (ht : ∀ ξ, 0 < q (p.a ξ) (p.b ξ) t)

/-- Rebase a local tilt to zero. The derivative does not need a separately
postulated measurement of the second row. -/
def recenter : Band Ω where
  r := p.root t
  a := ⟨fun ξ => p.a ξ/(1-p.a ξ*t),
    p.a.continuous.div (by fun_prop) (fun ξ => left_ne_zero_of_mul (ht ξ).ne')⟩
  b := ⟨fun ξ => p.b ξ/(1-p.b ξ*t),
    p.b.continuous.div (by fun_prop) (fun ξ => right_ne_zero_of_mul (ht ξ).ne')⟩
  ne := fun ξ => mul_ne_zero (p.ne ξ) (Real.sqrt_pos.mpr (ht ξ)).ne'
  gap := by
    intro ξ
    change p.b ξ/(1-p.b ξ*t) < p.a ξ/(1-p.a ξ*t)
    rw [← sub_pos,recenter_gap (ht ξ)]
    exact div_pos (sub_pos.mpr (p.gap ξ)) (ht ξ)

private theorem factor {a h : ℝ} (ha : 1 - a*t ≠ 0) :
    1 - a*(t+h) = (1 - a*t) * (1 - (a/(1-a*t))*h) := by
  field_simp
  ring

omit [CompactSpace Ω] in
theorem recenter_root (h : ℝ) :
    (p.recenter ht).root h = p.root (t+h) := by
  ext ξ
  change (p.r ξ * Real.sqrt (q (p.a ξ) (p.b ξ) t)) *
    Real.sqrt (q (p.a ξ/(1-p.a ξ*t)) (p.b ξ/(1-p.b ξ*t)) h) =
    p.r ξ * Real.sqrt (q (p.a ξ) (p.b ξ) (t+h))
  rw [mul_assoc,← Real.sqrt_mul (ht ξ).le]
  congr 2
  unfold q
  rw [factor (left_ne_zero_of_mul (ht ξ).ne'),factor (right_ne_zero_of_mul (ht ξ).ne')]
  ring

omit [CompactSpace Ω] in
theorem recenter_second {Y : C(Ω,ℝ)}
    (hy : ∀ ξ, Y ξ = p.r ξ *
      (halfSq (p.a ξ) (p.b ξ) / (Real.sqrt (q (p.a ξ) (p.b ξ) t))^3)) :
    (p.recenter ht).r * (p.recenter ht).widthSq = Y := by
  ext ξ
  rw [hy]
  change p.r ξ * Real.sqrt (q (p.a ξ) (p.b ξ) t) *
    (((p.a ξ/(1-p.a ξ*t) - p.b ξ/(1-p.b ξ*t))/2)^2) = _
  rw [recenter_gap (ht ξ)]
  have h := ht ξ
  generalize q (p.a ξ) (p.b ξ) t = d at *
  have he : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  unfold halfSq
  field_simp
  rw [show Real.sqrt d ^ 4 = d ^ 2 by rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt h.le]]
  ring

theorem read_rows (hs : p.NormalReadings S) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ X Y Z : C(Ω,ℝ), p.Rows t X Y Z →
      D.avg X ∈ readAlgebra D S ∧ D.avg Y ∈ readAlgebra D S := by
  have hm := (p.normalReadings_iff S).mp hs
  filter_upwards [p.positive_near,hm.eventually_nhds] with t hp hr
  intro X Y Z h
  have hc : Tendsto (fun h => t + h) (𝓝 (0:ℝ)) (𝓝 t) := by
    simpa using (continuous_const.add continuous_id : Continuous (fun h : ℝ => t+h)).tendsto 0
  have hs' : (p.recenter hp).NormalReadings S := by
    apply ((p.recenter hp).normalReadings_iff S).mpr
    filter_upwards [hc.eventually hr] with l hl
    rwa [p.recenter_root hp l]
  rw [show X = p.root t from ContinuousMap.ext h.1,← p.recenter_second hp h.2.1]
  exact ⟨mem_readAlgebra D S hr.self_of_nhds, (p.recenter hp).read_second D S hs'⟩

#print axioms read_second
#print axioms recenter_root
#print axioms recenter_second
#print axioms read_rows
end Band
end ADM.Slice.Signed
