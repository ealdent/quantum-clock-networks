import SliceContinuousActsExact
import SliceContinuousApproxMeasured

/-! # Choosing the tilt independently of the measurement and comparing actual finite tests -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace ContinuousMeter
open Pair
open Sample.Binary (site inclined inclined_jet inclined_good inclined_origin)
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {D : Readout Ω E} {F : Ω → Frame}
  {A U : Surface} {Z z : Jet} {e : V} {l : Cov} {r : Tilt Ω}
  {h : ℝ} {B : Surface → Op E} {𝒟 : Submodule ℂ (Surface → E)}
  {K L R : Module.End ℂ ↥𝒟} {μ : V →L[ℝ] ℝ} {v : E}


open Cone
/-- A surface and ambient covector chosen without knowing the readout or the state. -/
structure Setting (F : Ω → Frame) (z : Jet) (e : V) (l : Cov) where
  r : Tilt Ω
  real : r.Realizes F z e l
  μ : V →L[ℝ] ℝ
  calibrate : ∀ x, μ ((slant z e l r.t).2 x) = l x
  floor : r.a = 1/2

theorem SmoothFamily.settings (H : SmoothFamily F) (hz : z ∈ Multi.common F)
    (he : ∀ ξ, (F ξ).n z = e) (ξ₀ : Ω) :
    ∃ settings : ∀ l : Cov, Setting F z e l, ∀ l, 0 < (settings l).r.t := by
  have ht (l : Cov) : ∃ r : Tilt Ω, r.Realizes F z e l ∧ r.a = 1/2 := by
    obtain ⟨_,r,hr,_,ha⟩ := (H.tilts hz he ξ₀ l).exists
    exact ⟨r,hr,ha⟩
  choose r hr ha using ht
  have hm (l : Cov) : ∃ μ : V →L[ℝ] ℝ, ∀ x, μ ((slant z e l (r l).t).2 x) = l x := by
    obtain ⟨μ,hμ,_⟩ := (hr l).reading ξ₀
    exact ⟨μ,hμ⟩
  choose μ hμ using hm
  exact ⟨fun l => ⟨r l,hr l,μ l,hμ l,ha l⟩,fun l => (hr l).forward⟩

namespace Setting
variable (s : Setting F z e l) (α : Acts F D l h B 𝒟 K L R)

def residual (v : E) : E :=
  α.test (slant z e l s.r.t) s.μ v

theorem bound {δ : ℝ} (H : SmoothFamily F) (hh : h ≠ 0) (hδ : 0 ≤ δ)
    (ht : ∀ v, ‖s.residual α v‖ ≤ h^2 * δ * ‖v‖) :
    s.r.t^2 * ‖D.defect s.r.m s.r.m‖ ≤ 8 * δ := by
  have hb := α.metric_bound H s.real s.calibrate hh hδ (by rw [s.floor]; norm_num) ht
  rw [s.floor] at hb
  linarith

theorem exact_iff (H : SmoothFamily F) (hh : h ≠ 0) :
    (∀ v, s.residual α v = 0) ↔ s.r.m ∈ D.sharp :=
  α.exact_iff H s.real s.calibrate hh (by rw [s.floor]; norm_num)

open scoped Classical in
theorem finite_limit (H : SmoothFamily F) (ξ₀ : Ω) :
    ∃ T : Op E, (∀ v, T v = s.r.t^2 • s.residual α v) ∧
      Tendsto (fun j : Mesh.Stage Ω => s.real.measured D h ξ₀ (Mesh.refineAt j)) atTop (𝓝 T) := by
  refine ⟨(h:ℂ)^2 • D.defect s.r.f s.r.g,fun v => ?_,s.real.measured_limit D h ξ₀⟩
  exact (α.tilt H s.real s.calibrate v).symm

#print axioms bound
#print axioms exact_iff
#print axioms finite_limit

end Setting
#print axioms SmoothFamily.settings
end ContinuousMeter

end ADM.Slice
