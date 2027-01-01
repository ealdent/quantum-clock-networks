import SliceSignedGraphRows
import SliceEndpointNormals

/-! # The signed plane law from the actual ordered bracket tests -/
noncomputable section
namespace ADM.Slice.Signed
open Endpoint Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

open Cone ContinuousMeter
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    {F : Ω → Frame} {z : Jet} (H : SmoothFamily F) (hz : z ∈ Multi.common F) (ξ₀ : Ω)
    (i : (ℝ × ℝ) →L[ℝ] Cov) (hi : Function.Injective i)


namespace GraphRows
variable {ξ₀ : Ω} {i : (ℝ × ℝ) →L[ℝ] Cov} {p : Plane Ω} {x : ℝ × ℝ}
    (g : GraphRows F z ξ₀ i p x) {v w : ℝ × ℝ} {Y W : C(Ω,ℝ)}
include g

theorem normal : p.d x ∈ normalFamily F := ⟨_,g.patch,_,g.reading⟩

include H in
/-- Both continuous mixed symbols exist on every admitted tilt. -/
theorem exists_rows (v w : ℝ × ℝ) :
    ∃ Y W : C(Ω,ℝ), (∀ ξ, Y ξ = p.H x v w ξ / p.d x ξ) ∧
      ∀ ξ, W ξ = p.H x v w ξ := by
  have hc : Continuous (p.H x v w) :=
    ((i v).continuous.comp (up_continuous H g.patch ξ₀ (i w))).congr
      fun ξ => (g.raised v w ξ).symm
  exact ⟨⟨_,hc.div (p.d x).continuous g.ne⟩,⟨_,hc⟩,fun _ => rfl,fun _ => rfl⟩

theorem mul (hY : ∀ ξ, Y ξ = p.H x v w ξ / p.d x ξ)
    (hW : ∀ ξ, W ξ = p.H x v w ξ) : p.d x * Y = W := by
  ext ξ
  rw [ContinuousMap.mul_apply,hY,hW,mul_div_cancel₀ _ (g.ne ξ)]

include hz in
theorem mixed (hY : ∀ ξ, Y ξ = p.H x v w ξ / p.d x ξ) (η ξ : Ω) :
    ((i v).comp (pull (F ξ₀) z)) (fderiv ℝ (F ξ).n (slant z ((F ξ₀).n z) (i x) 1)
      (0,(i w).smulRight ((F η).n (slant z ((F ξ₀).n z) (i x) 1)))) = p.d x η * Y ξ := by
  have ha := normal_adapted (hz ξ₀) rfl
  rw [Sample.Binary.mixed_normal (g.patch ξ),ContinuousLinearMap.comp_apply,ha.proj_slant]
  let Z := slant z ((F ξ₀).n z) (i x) 1
  change i v (Sample.Binary.ratio (F ξ) (F η) Z • (F ξ).up Z (i w)) = p.d x η * Y ξ
  rw [map_smul,smul_eq_mul,slant_ratio ha (g.patch ξ),hY,g.raised,g.speed,g.speed]
  ring

include hz in
theorem right (hY : ∀ ξ, Y ξ = p.H x v w ξ / p.d x ξ) (ξ : Ω) :
    ((i v).comp (pull (F ξ₀) z)) ((slant z ((F ξ₀).n z) (i x) 1).2 ((F ξ).up (slant z ((F ξ₀).n z) (i x) 1) (i w))) =
      (p.d x * Y) ξ := by
  have ha := normal_adapted (hz ξ₀) rfl
  rw [ContinuousLinearMap.comp_apply,ha.proj_slant,ContinuousMap.mul_apply,hY,
    mul_div_cancel₀ _ (g.ne ξ),g.raised]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {D : Readout Ω E} {h : ℝ} {B : Surface → Pair.Op E} {𝒟 : Submodule ℂ (Surface → E)}
    {K L R : Module.End ℂ ↥𝒟}
    (a : Acts F D (i w) h B 𝒟 K L R)

include H hz in
theorem test (hY : ∀ ξ, Y ξ = p.H x v w ξ / p.d x ξ)
    (hW : ∀ ξ, W ξ = p.H x v w ξ) (u : E) :
    a.test (slant z ((F ξ₀).n z) (i x) 1) ((i v).comp (pull (F ξ₀) z)) u =
      (-(h:ℂ)^2) • ((D.avg W - D.avg (p.d x) * D.avg Y) u) := by
  rw [a.bracket H g.patch (g.mixed hz hY) (g.right hz hY),Readout.defect,g.mul hY hW]

include H hz in
theorem vanish_iff (hh : h ≠ 0) (hY : ∀ ξ, Y ξ = p.H x v w ξ / p.d x ξ)
    (hW : ∀ ξ, W ξ = p.H x v w ξ) :
    (∀ u, a.test (slant z ((F ξ₀).n z) (i x) 1) ((i v).comp (pull (F ξ₀) z)) u = 0) ↔
    D.avg (p.d x) * D.avg Y = D.avg W := by
  have hn : -(h:ℂ)^2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh))
  constructor
  · intro he
    apply Eq.symm
    apply sub_eq_zero.mp
    apply ContinuousLinearMap.ext
    intro u
    exact (smul_eq_zero.mp ((g.test H hz a hY hW u).symm.trans (he u))).resolve_left hn
  · intro he u
    rw [g.test H hz a hY hW,he,sub_self,ContinuousLinearMap.zero_apply,smul_zero]

end GraphRows

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {D : Readout Ω E} {h : ℝ} {B : Surface → Pair.Op E} {𝒟 : Submodule ℂ (Surface → E)}
    {K : Module.End ℂ ↥𝒟} {P Q : Cov → Module.End ℂ ↥𝒟}
    (α : ∀ l, Acts F D l h B 𝒟 K (P l) (Q l))
    (hh : h ≠ 0) (m : Mean Ω)
    (hfac : ∀ A ∈ normalFamily F, ∀ Y W : C(Ω,ℝ),
      D.avg A * D.avg Y = D.avg W → m.avg A * m.avg Y = m.avg W)

include hh hfac in
/-- Only tests along the chosen tilt plane are needed. -/
theorem graph_law_on
    (htest : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ∀ v w u,
      (α (i w)).test (slant z ((F ξ₀).n z) (i x) 1) ((i v).comp (pull (F ξ₀) z)) u = 0) :
    (graph H hz ξ₀ i hi).Law m := by
  filter_upwards [graph_rows H hz ξ₀ i hi,htest] with x g ht v w Y W hY hW
  exact hfac _ g.normal Y W ((g.vanish_iff H hz (α (i w)) hh hY hW).mp (ht v w))

include hh hfac in
theorem graph_law_near
    (htest : ∀ᶠ Z in 𝓝 z, Z ∈ Multi.common F → ∀ l μ u, (α l).test Z μ u = 0) :
    (graph H hz ξ₀ i hi).Law m := by
  apply graph_law_on H hz ξ₀ i hi α hh m hfac
  filter_upwards [graph_rows H hz ξ₀ i hi,
    (slant_tendsto z ((F ξ₀).n z) i).eventually htest] with x g ht v w u
  exact ht g.patch _ _ u

include hh hfac in
theorem graph_law
    (htest : ∀ Z ∈ Multi.common F, ∀ l μ u, (α l).test Z μ u = 0) :
    (graph H hz ξ₀ i hi).Law m :=
  graph_law_near H hz ξ₀ i hi α hh m hfac (Eventually.of_forall htest)

#print axioms GraphRows.vanish_iff
#print axioms graph_law_on
#print axioms graph_law_near
#print axioms graph_law
end ADM.Slice.Signed
