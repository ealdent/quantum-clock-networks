import SliceHolonomyPaired
import SliceEventsRegularTorus

/-! # Spatial continuity from radial probes and norm decay at zeros -/
noncomputable section
namespace ADM.Slice.Holonomy
open Pair Filter Set
open ContinuousMeter (Readout N SmoothFamily)
open Endpoint.TwoSite (FitsAt Pulses periodic)
open LocalAction (ClassData Stays LawAt)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1700000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A G C : Surface} {U : Set Surface}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟}
  {x y : X} {P Q : X → ℝ} {l : Cov} {μ ν : V →L[ℝ] ℝ} {v : E}
variable {T : Transport E}
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [CompleteSpace E]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E}
  {k : ℂ} {h : ℝ} {p u : C(Ω,ℝ)}

namespace Marks
variable (r : Marks T U F M h)
include r

/-- Vary the site on A while holding the slope furnished by G fixed.
The comparison uses the direct path from each translated surface to A.
Two independently transported terms have limits, so no uniform bound on
the zeroth-order correction or its derivative is needed. -/
theorem site_limit (c : ClassData U F) (H : SmoothFamily F) (hc : T.Coherent U M)
    (hs : Events.Shifts U) (hh : h ≠ 0) (ha : A ∈ U) (hg : G ∈ U) (he : G x = A x)
    (μ : V →L[ℝ] ℝ) (v : E) :
    Tendsto (fun y => (M A y).avg (N F μ (A y,fderiv ℝ G x)) v)
      (𝓝 x) (𝓝 ((M A x).avg (N F μ (A x,fderiv ℝ G x)) v)) := by
  let m := r.atSite x 0
  let e : X → V := fun y => A y - A x
  let B : X → Surface := fun y z => G z + e y
  have h0 : B x = G := by ext1 z; simp [B,e]
  have hB (y : X) : B y x = A y := by simp [B,e,he]
  have hJ (y : X) : jet (B y) x = (A y,fderiv ℝ G x) :=
    Prod.ext (hB y) (fderiv_add_const (e y))
  have ht : Tendsto e (𝓝 x) (𝓝 0) := by
    simpa only [e,sub_self] using ((c.smooth _ ha).continuous.tendsto x).sub_const (A x)
  have hU : ∀ᶠ y in 𝓝 x, B y ∈ U := ht.eventually (hs G hg)
  have hL (Ψ : ↥m.domain) :
      Tendsto (fun y => T.move A (B y) (Ψ.val (B y))) (𝓝 x)
        (𝓝 (T.move A (B x) (Ψ.val (B x)))) := by
    rw [h0]
    exact (m.radial.to_anchor ha (r.zeros x G hg) Ψ).comp ht
  let κ := -Complex.I * (h:ℂ)
  have hk : κ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hh)
  let Φ := m.unit (m.center ha μ v)
  let Ψ := m.unit (m.radial.sectionAt ha v)
  let out : X → E := fun y => κ⁻¹ • (T.move A (B y) (Φ.val (B y)) -
    μ (e y) • T.move A (B y) (Ψ.val (B y)))
  have hs' : Tendsto out (𝓝 x) (𝓝 (out x)) := by
    have hu : Tendsto (fun y => μ (e y)) (𝓝 x) (𝓝 (μ (e x))) :=
      (μ.continuous.comp ((c.smooth _ ha).continuous.sub continuous_const)).tendsto _
    exact tendsto_const_nhds.smul ((hL Φ).sub (hu.smul (hL Ψ)))
  have ho : ∀ᶠ y in 𝓝 x, out y = (M A y).avg (N F μ (A y,fderiv ℝ G x)) v := by
    filter_upwards [hU] with y hy
    unfold out Φ Ψ
    rw [m.unit_mark c H ha hy,map_add,map_smul,
      hc A ha (B y) hy y x (hB y).symm,T.undo,hJ,smul_move,hB]
    change κ⁻¹ • (κ • _ + μ (e y) • _ - μ (e y) • _) = _
    rw [add_sub_cancel_right,inv_smul_smul₀ hk]
  rw [← ho.self_of_nhds]
  exact hs'.congr' ho

end Marks
#print axioms Marks.site_limit
end ADM.Slice.Holonomy
