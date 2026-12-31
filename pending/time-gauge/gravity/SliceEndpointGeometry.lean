import SliceEndpointGeometryRows

/-! # The ordered endpoint law is exactly the vanishing centered bracket test -/
noncomputable section
namespace ADM.Slice.Endpoint
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Cone ContinuousMeter
variable {Ω : Type} [TopologicalSpace Ω] {F : Ω → Frame} {z : Jet} {l : Cov}
variable (H : SmoothFamily F) (hz : z ∈ Multi.common F) (ξ₀ : Ω)
  (hr : ∀ ξ, 0 < timeForm (F ξ₀) z ((F ξ).n z)) (hl : l ≠ 0)

variable [CompactSpace Ω] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {D : Readout Ω E} {h : ℝ} {B : Surface → Pair.Op E}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟}
  (a : Acts F D l h B 𝒟 K L R)

include H hz in
theorem GeometricRows.test {t : ℝ} {X Y W : C(Ω,ℝ)}
    (g : GeometricRows F z ξ₀ l t X Y W) (v : E) :
    a.test (slant z ((F ξ₀).n z) l t) (l.comp (pull (F ξ₀) z)) v =
      (-(h:ℂ)^2) • ((D.avg W - D.avg X * D.avg Y) v) := by
  rw [a.bracket H g.patch (g.mixed hz) (g.right hz),Readout.defect,g.mul]

include H hz in
theorem GeometricRows.vanish_iff {t : ℝ} {X Y W : C(Ω,ℝ)}
    (g : GeometricRows F z ξ₀ l t X Y W) (hh : h ≠ 0) :
    (∀ v, a.test (slant z ((F ξ₀).n z) l t) (l.comp (pull (F ξ₀) z)) v = 0) ↔
      D.avg X * D.avg Y = D.avg W := by
  have hn : -(h:ℂ)^2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh))
  constructor
  · intro he
    apply Eq.symm
    apply sub_eq_zero.mp
    apply ContinuousLinearMap.ext
    intro v
    exact (smul_eq_zero.mp ((g.test H hz ξ₀ a v).symm.trans (he v))).resolve_left hn
  · intro he v
    rw [g.test H hz ξ₀ a,he,sub_self,ContinuousLinearMap.zero_apply,smul_zero]

/-- The same pulse, covector and reference geometry are used throughout
the two-sided neighborhood. No commutativity is required of the readout. -/
theorem geometry_law_iff (hh : h ≠ 0) :
    (geometry H hz ξ₀ hr hl).Law D.avg ↔
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, a.test (slant z ((F ξ₀).n z) l t)
        (l.comp (pull (F ξ₀) z)) v = 0 := by
  constructor
  · intro hL
    filter_upwards [hL,geometry_rows H hz ξ₀ hr hl] with t ht he
    obtain ⟨X,Y,W,hg,hm⟩ := ht
    exact ((he X Y W hg).vanish_iff H hz ξ₀ a hh).mpr hm
  · intro hZ
    filter_upwards [hZ,geometry_exists H hz ξ₀ hr hl] with t ht he
    obtain ⟨X,Y,W,hg,hv⟩ := he
    exact ⟨X,Y,W,hg,(hv.vanish_iff H hz ξ₀ a hh).mp ht⟩

theorem geometry_law (hh : h ≠ 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, a.test (slant z ((F ξ₀).n z) l t)
      (l.comp (pull (F ξ₀) z)) v = 0) :
    (geometry H hz ξ₀ hr hl).Law D.avg :=
  (geometry_law_iff H hz ξ₀ hr hl a hh).mpr he

#print axioms GeometricRows.test
#print axioms GeometricRows.vanish_iff
#print axioms geometry_law_iff
#print axioms geometry_law
end ADM.Slice.Endpoint
